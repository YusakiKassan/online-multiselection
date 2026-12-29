import Lean.Replay

/-!
Invoked by `./verify.sh` in a fresh build directory.
This rechecks the compiled declarations reached from the Dag umbrella.
Audit.lean separately checks source coverage and transitive axiom dependencies.
-/

open Lean

/-- Keep the kernel environment cumulative. Each module gets a fresh
elaborator name index, since two modules can generate private declarations
with equal user names but different full kernel names. -/
structure Block where
  mod : Name
  imports : Array Name
  constants : Std.HashMap Name ConstantInfo

def replayModules (base : Environment) (blocks : Array Block)
    (expected : Nat) : IO Environment := do
  let mut result := base
  let mut done : NameSet := {}
  let mut checked := 0
  let mut todo := blocks.reverse
  while !todo.isEmpty do
    let mut later := #[]
    for chunk in todo do
      unless chunk.imports.all done.contains do
        later := later.push chunk
        continue
      if done.contains chunk.mod then
        throw <| IO.userError s!"Repeated module {chunk.mod}"
      let before := result.toKernelEnv
      -- The loader has rejected baseline collisions and compared every
      -- repeated TheoremVal, including its proof. Keep each copy until
      -- its first use in topological order, independent of discovery order.
      let mut fresh : Std.HashMap Name ConstantInfo := {}
      for (n, ci) in chunk.constants do
        if (before.find? n).isNone then
          fresh := fresh.insert n ci
        else unless ci matches .thmInfo _ do
          throw <| IO.userError s!"Repeated non-theorem {n} in {chunk.mod}"
      result ← Environment.replay fresh (Environment.ofKernelEnv before)
      for (n, _) in chunk.constants do
        if (result.toKernelEnv.find? n).isNone then
          throw <| IO.userError s!"Missing {n} after checking {chunk.mod}"
      checked := checked + fresh.size
      done := done.insert chunk.mod
    if later.size == todo.size then
      throw <| IO.userError "Cyclic or incomplete project imports"
    todo := later
  unless done.toList.length == blocks.size && checked == expected do
    throw <| IO.userError "Incomplete per-module replay"
  IO.println s!"Checked {blocks.size} modules in import order with {checked} distinct declarations."
  return result

/-- Load only the external imports actually requested by the project.
Reading a project object in this pass does not load it into the kernel. -/
def baselineImports : IO (Array Import) := do
  let mut seen : NameSet := {}
  let mut todo := [`Dag.Stage3]
  let mut imports : Array Import := #[{module := `Lean}]
  repeat
    let m :: rest := todo | break
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    let (data, _) ← readModuleData (← findOLean m)
    for imp in data.imports do
      if (`Dag).isPrefixOf imp.module then
        todo := imp.module :: todo
      else if (`Mathlib).isPrefixOf imp.module || imp.module == `Init then
        unless imports.any (fun i => i.module == imp.module) do
          imports := imports.push {module := imp.module}
      else
        throw <| IO.userError s!"Unrecognized external dependency {imp.module}"
  return imports

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules (← baselineImports) {} (trustLevel := 0)
  if base.header.moduleNames.any ((`Dag).isPrefixOf ·) then
    throw <| IO.userError "Baseline already imports Dag"

  -- Read project objects as data. No project declaration enters the baseline.
  let mut pending := [`Dag.Stage3]
  let mut seen : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut blocks : Array Block := #[]
  let mut auxiliaries : List DefinitionVal := []
  let mut theorems := 0
  let mut duplicates := 0
  repeat
    let mod :: rest := pending | break
    pending := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    let (data, _) ← readModuleData (← findOLean mod)
    -- Legacy modules contain private declarations and complete proof terms in one file.
    if data.isModule then
      throw <| IO.userError s!"Cannot replay {mod} from a split .olean"
    let mut deps := #[]
    let mut chunk : Std.HashMap Name ConstantInfo := {}
    for imp in data.imports do
      if (`Dag).isPrefixOf imp.module then
        pending := imp.module :: pending
        deps := deps.push imp.module
      else unless base.header.moduleNames.contains imp.module do
        throw <| IO.userError s!"Unexpected external import {imp.module} in {mod}"
    for ci in data.constants do
      if (base.checked.get.find? ci.name).isSome then
        throw <| IO.userError s!"Declaration {ci.name} already exists in the baseline"
      if ci.isUnsafe || ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected axiom or unsafe declaration {ci.name} in {mod}"
      if ci.isPartial then
        let .defnInfo v := ci | throw <| IO.userError s!"Invalid declaration {ci.name}"
        auxiliaries := v :: auxiliaries
        continue
      -- Independent modules can generate identical equation theorems. Compare
      -- the entire TheoremVal, including the proof, before sharing one check.
      if let some old := decls[ci.name]? then
        match old, ci with
        | .thmInfo a, .thmInfo b =>
          if a == b then
            duplicates := duplicates + 1
            chunk := chunk.insert ci.name ci
            continue
        | _, _ => pure ()
        throw <| IO.userError s!"Conflicting declaration {ci.name} in {mod}"
      if ci matches .thmInfo _ then theorems := theorems + 1
      decls := decls.insert ci.name ci
      chunk := chunk.insert ci.name ci
    blocks := blocks.push ⟨mod,deps,chunk⟩

  if theorems == 0 then throw <| IO.userError "No Dag theorems found"
  let mut result ← replayModules base blocks decls.size
  let kernelEnv := result.checked.get
  for (name, _) in decls do
    if (kernelEnv.find? name).isNone then
      throw <| IO.userError s!"Missing replayed declaration {name}"

  -- Lean's replay skips partial definitions. Check each compiler-generated
  -- recursive implementation separately *after* validating every proof.
  for v in auxiliaries do
    let .str parent "_unsafe_rec" := v.name
      | throw <| IO.userError s!"Unexpected partial declaration {v.name}"
    unless decls.contains parent && v.all == [v.name] do
      throw <| IO.userError s!"Unsupported recursive auxiliary {v.name}"
    match (Environment.ofKernelEnv result.toKernelEnv).addDeclCore 0 (.mutualDefnDecl [v]) none with
    | .ok updated => result := updated
    | .error err => throw <| IO.userError (← err.toMessageData {} |>.toString)
    if (result.checked.get.find? v.name).isNone then
      throw <| IO.userError s!"Missing replayed auxiliary {v.name}"

  IO.println s!"Dag kernel replay passed. {seen.toList.length} modules, \
    {decls.size} safe declarations ({theorems} distinct theorem declarations), \
    {duplicates} identical theorem copies, {auxiliaries.length} recursive auxiliaries."
