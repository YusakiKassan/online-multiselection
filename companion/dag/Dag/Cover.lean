import Dag.Compression

/-! Appendix A. The traversal after contracting unary arcs.
A stop holds its descendant records. A split flattens a list of children
by binary concatenation. Parent pointers are oriented from smaller to larger. -/
namespace Dag.Compression
open Relation Finset
variable {V : Type*}

inductive Plan (V : Type*)
  | stop (atRoot : Bool) (a b : V) (payload : List (V × V))
  | split (l r : Plan V)

def Plan.input : Plan V → List (V × V)
  | .stop _ _ _ es => es
  | .split l r => l.input ++ r.input

def Plan.stops : Plan V → ℕ
  | .stop true _ _ _ => 0
  | .stop false _ _ _ => 1
  | .split l r => l.stops + r.stops

/-- Parent paths may include equal representatives (no emitted edge). -/
inductive Climb (ps : List (V × V)) (x : V) : V → Prop
  | base : Climb ps x x
  | next {a b : V} (init : Climb ps x a) (step : a = b ∨ (a,b) ∈ ps) : Climb ps x b

/-- Local checks on a stopping pair. The final chain is used only at roots. -/
def Plan.Valid (rank : V → ℕ) (ps : List (V × V)) (roots : List V) : Plan V → Prop
  | .stop root a b es =>
    rank a ≤ rank b ∧ (root = true → a ∈ roots ∧ b ∈ roots) ∧
    ∀ x y, (x,y) ∈ es → Climb ps x a ∧ Climb ps b y
  | .split l r => l.Valid rank ps roots ∧ r.Valid rank ps roots

variable [DecidableEq V]

def Plan.emit : Plan V → List (V × V)
  | .stop root a b _ => if root = true ∨ a = b then [] else [(a,b)]
  | .split l r => l.emit ++ r.emit

noncomputable def Plan.output (p : Plan V) (ps : List (V × V)) (roots : List V) :=
  ps ++ (chain roots).toList ++ p.emit

theorem Plan.emission_bound (p : Plan V) : p.emit.length ≤ p.stops := by
  induction p with
  | stop root a b es => cases root <;> simp [emit, stops]; split <;> simp
  | split l r hl hr =>
    rw [emit, List.length_append, stops]
    exact Nat.add_le_add hl hr

theorem Plan.output_bound (p : Plan V) (ps : List (V × V)) (roots : List V) :
    (p.output ps roots).length ≤ ps.length + (roots.length - 1) + p.stops := by
  simp only [output, List.length_append, length_toList]
  exact Nat.add_le_add (Nat.add_le_add_left (chain_size roots) _) p.emission_bound

variable {p : Plan V} {ps : List (V × V)} {roots : List V} {r : V → ℕ}
  {s : Edges V} {x y : V}

omit [DecidableEq V] in
theorem Climb.reach (h : Climb ps x y) (inc : ∀ a b, (a,b) ∈ ps → edge s a b) :
    ReflTransGen (edge s) x y := by
  induction h with
  | base => exact .refl
  | next _ e ih =>
    rcases e with rfl | e'
    · exact ih
    · exact .tail ih (inc _ _ e')

theorem Plan.emit_increasing (hr : Function.Injective r) (h : p.Valid r ps roots) :
    ∀ a b, (a,b) ∈ p.emit → r a < r b := by
  induction p with
  | stop root u v es =>
    intro a b e
    rw [emit] at e
    split at e
    · simp at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
      exact lt_of_le_of_ne h.1 (fun he => by rename_i hn; exact hn (.inr (hr he)))
  | split l q hl hq =>
    intro a b e
    exact (List.mem_append.mp e).elim (hl h.1 _ _) (hq h.2 _ _)

theorem Plan.route (hr : Function.Injective r) (h : p.Valid r ps roots)
    (sorted : roots.Pairwise fun a b => r a < r b)
    (par : ∀ a b, (a,b) ∈ ps → edge s a b)
    (final : chain roots ⊆ s)
    (links : ∀ a b, (a,b) ∈ p.emit → edge s a b)
    (e : (x,y) ∈ p.input) : ReflTransGen (edge s) x y := by
  induction p with
  | split l q hl hq =>
    rcases List.mem_append.mp e with el | eq
    · exact hl h.1 (fun a b he => links a b (List.mem_append_left _ he)) el
    · exact hq h.2 (fun a b he => links a b (List.mem_append_right _ he)) eq
  | stop root a b es =>
    obtain ⟨hle, hroot, paths⟩ := h
    obtain ⟨ha, hb⟩ := paths x y e
    apply (ha.reach par).trans
    apply ReflTransGen.trans _ (hb.reach par)
    by_cases he : a = b
    · subst b; exact .refl
    by_cases hroot' : root = true
    · obtain ⟨h1,h2⟩ := hroot hroot'
      have lt := lt_of_le_of_ne hle (fun eq => he (hr eq))
      exact (TransGen.mono (fun _ _ hmem => final hmem)
        (chain_reach sorted h1 h2 lt)).to_reflTransGen
    · exact .single (links a b (by simp [emit, hroot', he]))

theorem Plan.certify (hr : Function.Injective r) (h : p.Valid r ps roots)
    (sorted : roots.Pairwise fun a b => r a < r b)
    (forest : ∀ a b, (a,b) ∈ ps → r a < r b)
    (input : ∀ a b, (a,b) ∈ p.input → r a < r b) :
    Increasing r (p.output ps roots).toFinset ∧
    Covers (records p.input) (p.output ps roots).toFinset := by
  constructor
  · intro a b e
    simp only [edge, List.mem_toFinset, output, List.mem_append, mem_toList] at e
    rcases e with (he | he) | he
    · exact forest a b he
    · exact chain_increasing sorted a b he
    · exact emit_increasing hr h a b he
  · intro a b e
    have path : ReflTransGen (edge (p.output ps roots).toFinset) a b :=
      route hr h sorted (fun x y hxy => by simp [edge, output, hxy])
        (by intro z hz; simp [output, hz]) (fun x y hxy => by simp [edge, output, hxy]) e
    exact (reflTransGen_iff_eq_or_transGen.mp path).resolve_left
      (fun eq => (input a b e).ne (congrArg r eq.symm))

variable [Fintype V] {xs : List V}

theorem compressed_correct (he : Extension (records p.input) xs)
    (h : p.Valid (fun x => xs.idxOf x) ps roots)
    (sorted : roots.Pairwise fun a b => xs.idxOf a < xs.idxOf b)
    (forest : ∀ a b, (a,b) ∈ ps → xs.idxOf a < xs.idxOf b) :
    Correct (records p.input) xs (select xs p.input (some (p.output ps roots))) := by
  apply select_correct he
  intro out eq
  cases eq
  apply Plan.certify _ h sorted forest he.2
  intro a b hab
  have ha := List.idxOf_lt_length_iff.mpr (he.mem a)
  have hb := List.idxOf_lt_length_iff.mpr (he.mem b)
  change xs.idxOf a = xs.idxOf b at hab
  have hget : xs[xs.idxOf a] = xs[xs.idxOf b] := by simp only [hab]
  simpa only [List.getElem_idxOf ha, List.getElem_idxOf hb] using hget

end Dag.Compression

namespace Dag.Compression
open Relation Finset

/-- A loss is indexed by the old pair and its step, i.e. the child of
an uncompressed arc. Interior vertices of a contracted path need not be tested. -/
structure Segments (N : Type*) (count : ℕ) where
  parent : N → N
  valid : N → Prop
  bottom : Fin count → N
  top : Fin count → N
  arc : Fin count → Finset N
  start : ∀ i, valid (bottom i)
  finish : ∀ i, ¬ valid (top i)
  path : ∀ i, ReflTransGen (fun u v => u ∈ arc i ∧ parent u = v) (bottom i) (top i)
  separate : ∀ i j, i ≠ j → Disjoint (arc i) (arc j)

variable {N : Type*} {count : ℕ}

theorem Segments.crossing (s : Segments N count) (i : Fin count) :
    ∃ u ∈ s.arc i, s.valid u ∧ ¬ s.valid (s.parent u) := by
  by_contra! hn
  have follow : ∀ v, ReflTransGen (fun u w => u ∈ s.arc i ∧ s.parent u = w)
      (s.bottom i) v → s.valid v := by
    intro v p
    induction p with
    | refl => exact s.start _
    | tail _ e ih => exact e.2 ▸ hn _ e.1 ih
  exact s.finish i (follow _ (s.path i))

noncomputable def Segments.losses [Fintype N] (s : Segments N count) : Finset N := by
  classical
  exact univ.filter fun u => s.valid u ∧ ¬ s.valid (s.parent u)

theorem Segments.stops_le_losses [Fintype N] (s : Segments N count) :
    count ≤ s.losses.card := by
  classical
  choose f ha hv using s.crossing
  have maps : Set.MapsTo f (↑(univ : Finset (Fin count))) (↑s.losses) :=
    fun i _ => mem_filter.mpr ⟨mem_univ _, hv i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    exact disjoint_left.mp (s.separate i j h) (ha i) (e.symm ▸ ha j)
  simpa using card_le_card_of_injOn f maps inj.injOn

theorem Plan.bound_by_losses {V : Type*} [DecidableEq V] [Fintype N]
    (p : Plan V) (ps : List (V × V)) (roots : List V) (s : Segments N p.stops) :
    (p.output ps roots).length ≤ ps.length + (roots.length - 1) + s.losses.card :=
  (p.output_bound ps roots).trans (Nat.add_le_add_left s.stops_le_losses _)

end Dag.Compression
