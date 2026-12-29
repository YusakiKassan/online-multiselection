import Dag.Stage3
import Lean

/-!
Invoked by `./verify.sh` in a fresh build directory. Importing the library gives this command the compiled
kernel declarations. Lean's axiom collector follows their types and bodies.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  -- Catch a source file accidentally omitted from the umbrella import.
  for file in ← (System.FilePath.mk "Dag").walkDir do
    if file.extension == some "lean" then
      let mod ← moduleNameOfFileName file none
      unless modules.contains mod do
        throwError "Dag does not import {mod} ({file})"

  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut moduleCount := 0
  let mut declarationCount := 0
  let mut theoremCount := 0
  let mut privateCount := 0
  -- Select by source module so that private and generated names are included.
  -- Share the visited set across all roots, including non-theorem declarations.
  for mod in modules, data in env.header.moduleData do
    unless (`Dag).isPrefixOf mod do continue
    moduleCount := moduleCount + 1
    for decl in data.constants do
      declarationCount := declarationCount + 1
      if wasOriginallyTheorem env decl.name then
        theoremCount := theoremCount + 1
        if isPrivateName decl.name then privateCount := privateCount + 1
      let start := state.axioms.size
      let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
      state := next
      for i in [start:state.axioms.size] do
        let ax := state.axioms[i]!
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in the dependencies of {decl.name} ({mod})"

  if theoremCount == 0 then throwError "No Dag theorems found"
  -- The collector skips unknown constants. Treat any such gap as an error.
  let kernelEnv := env.checked.get
  for name in state.visited do
    if (kernelEnv.find? name).isNone then
      throwError "Missing kernel declaration {name}"
  logInfo m!"Dag audit passed. {moduleCount} modules, {declarationCount} declarations, \
    {theoremCount} theorem declarations ({privateCount} private). Axioms {toString state.axioms.toList}"

#print axioms Dag.acyclic_iff_extension
#print axioms Dag.M_pos
#print axioms Dag.M_le_factorial
#print axioms Dag.cut_append
#print axioms Dag.adaptive_correct
#print axioms Dag.extension_fibres
#print axioms Dag.window_table_count
#print axioms Dag.joint_with_loss
#print axioms Dag.joint_long_windows
#print axioms Dag.joint_on_marks
#print axioms Dag.Compression.chain_correct
#print axioms Dag.Compression.fallback_correct
#print axioms Dag.Compression.Covers.paths
#print axioms Dag.Compression.Covers.M_le
#print axioms Dag.Compression.compressed_correct
#print axioms Dag.Compression.Plan.bound_by_losses
#print axioms Dag.Buffer.fetch_spec
#print axioms Dag.Buffer.decode
#print axioms Dag.Buffer.split_count
#print axioms Dag.Buffer.buffered_online
#print axioms Dag.Tree.bounded_comparisons
#print axioms Dag.Tree.hard_extension
#print axioms Dag.Law.event_bound
#print axioms Dag.adaptive_time
#print axioms Dag.Intervals.local_product
#print axioms Dag.Intervals.disjoint_budget
#print axioms Dag.two_depth_expected
#print axioms Dag.Decoding.unique
#print axioms Dag.Decoding.records_bound
#print axioms Dag.sort_and_serve_correct
#print axioms Dag.sort_chain_correct
#print axioms Dag.Scale.Tail.sum_bound
#print axioms Dag.Scale.Grid.density
#print axioms Dag.Scale.Grid.Encoding.bound
#print axioms Dag.Scale.Grid.joint_bound
#print axioms Dag.Scale.realize
#print axioms Dag.Scale.transfer_local
#print axioms Dag.Scale.Grid.joint_from_blocks
#print axioms Dag.Compression.Merges.paths
#print axioms Dag.Compression.Merges.initial_segment
#print axioms Dag.Compression.Merges.Arcs.loss_injection
#print axioms Dag.Compression.alternating_correct
#print axioms Dag.Compression.Neighbours.arity
#print axioms Dag.Compression.choice_of_blocks
#print axioms Dag.Compression.Coins.missing
#print axioms Dag.Compression.Coins.weighted
#print axioms Dag.Compression.Coins.loss_mean
#print axioms Dag.Compression.mean_new_blocks
#print axioms Dag.Compression.Rounds.mean_work
#print axioms Dag.Compression.Rounds.mean_output
#print axioms Dag.Law.concentration
#print axioms Dag.Independent.bounded_differences
#print axioms Dag.Windows.linear_mean
#print axioms Dag.Windows.changes
#print axioms Dag.Windows.adaptive_with_Z
#print axioms Dag.Windows.simultaneous
#print axioms Dag.Scale.Grid.plays_card
#print axioms Dag.Scale.Grid.greedy
#print axioms Dag.Scale.Grid.degree_sum
#print axioms Dag.Scale.Grid.encoding_exists
#print axioms Dag.Slices.disjoint_prices
#print axioms Dag.Scale.Grid.Shape.toPrices
#print axioms Dag.Scale.Dyadic.scales
#print axioms Dag.Scale.early_price
#print axioms Dag.Scale.Weak.maximum
#print axioms Dag.Scale.Weak.predecessor
#print axioms Dag.Scale.joint_count
#print axioms Dag.Compression.Neighbours.parents_le
#print axioms Dag.Compression.Half.average
#print axioms Dag.Compression.Half.sample_mean
#print axioms Dag.Compression.Half.losses
#print axioms Dag.Compression.Process.bounds
#print axioms Dag.Clock.window
#print axioms Dag.Clock.Timeline.total_chain
#print axioms Dag.Clock.live_slots
#print axioms Dag.Clock.prefix_rank
#print axioms Dag.Clock.Paths.closed
#print axioms Dag.Clock.OrderedPaths.pack
#print axioms Dag.Clock.ages
#print axioms Dag.Clock.left_paths
#print axioms Dag.Clock.rank_total
#print axioms Dag.Clock.accounting
#print axioms Dag.Heap.flags
#print axioms Dag.Heap.Ledger.flag_bound
#print axioms Dag.Heap.expansion
#print axioms Dag.Heap.Ledger.Refills.linear
#print axioms Dag.Heap.Frame.frontier
#print axioms Dag.Heap.Driver.explore
#print axioms Dag.Heap.Driver.exact_selection
#print axioms Dag.Heap.Driver.linear
#print axioms Dag.Heap.exactDriver
#print axioms Dag.Clock.Live.bound
#print axioms Dag.Clock.combined
#print axioms Dag.Heap.Load.shape
#print axioms Dag.Heap.Load.key
#print axioms Dag.Heap.Calls.linear
#print axioms Dag.Heap.Driver.measured
#print axioms Dag.Compression.Merges.arity_of_blocks
#print axioms Dag.Compression.Merges.retired_single
#print axioms Dag.Compression.Merges.dummy
#print axioms Dag.Compression.Merges.prefix_iff
#print axioms Dag.Compression.Merges.word_lt
#print axioms Dag.Compression.Merges.total_bits
#print axioms Dag.Compression.Merges.linear_trie
#print axioms Dag.Compression.Merges.constant_stop
#print axioms Dag.Compression.Merges.stop_bound
#print axioms Dag.Compression.Merges.result_size
#print axioms Dag.Compression.Merges.route
#print axioms Dag.Compression.Merges.compressed
#print axioms Dag.Compression.Coins.tail
#print axioms Dag.Compression.Coins.local_burden
#print axioms Dag.Compression.Coins.burden_mean
#print axioms Dag.Compression.Half.three_rows
#print axioms Dag.Compression.Process.Traces.failure
#print axioms Dag.Compression.Process.caps
#print axioms Dag.Compression.Process.exponential
#print axioms Dag.Compression.Build.degree
#print axioms Dag.Compression.Build.leaves
#print axioms Dag.Compression.Build.Run.log_strict
#print axioms Dag.Compression.Build.Run.fits
#print axioms Dag.Compression.Build.Run.choice
#print axioms Dag.Compression.Build.Run.actual_size
#print axioms Dag.Compression.Build.Run.raw_correct
#print axioms Dag.Compression.Build.Run.per_round
#print axioms Dag.Compression.Build.Run.bounded
#print axioms Dag.Compression.Build.Refresh.half
#print axioms Dag.Compression.Build.Refresh.lists
#print axioms Dag.Compression.Build.Experiment.mean
#print axioms Dag.Compression.Build.Experiment.tail
#print axioms Dag.Compression.Build.Minimal.limit
#print axioms Dag.Compression.Build.Experiment.four_caps
