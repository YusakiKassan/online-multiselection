import Dag.Trie

/-! Nonroot stopping nodes from the actual compressed levels. Use
the time of the last valid pair only in the proof of the size bound. -/
namespace Dag.Compression.Merges
open Finset
open scoped Classical
noncomputable section
variable {V R : Type*} [Fintype R] {rank : V → ℕ} {ps : List (V × V)}
  (F : Merges R rank ps)
abbrev StopKey := ℕ × PairId
def stopKey (H : ℕ) (r : R) : StopKey := (F.stop H r,F.pairAt (F.stop H r) r)
def nonroots (H : ℕ) := (univ.filter fun r => ¬ F.valid H r).image (F.stopKey H)

omit [Fintype R] in
theorem lost_once {H} {r : R} (bad : ¬ F.valid H r) :
    ∃ t < H, F.loss t r := by
  induction H with
  | zero => exact (bad (F.valid_zero _)).elim
  | succ t ih =>
    by_cases good : F.valid t r
    · exact ⟨t,by omega,good,bad⟩
    obtain ⟨u,hu,h⟩ := ih good
    exact ⟨u,by omega,h⟩

theorem same_stop_loss {H t} {r s : R} (lt : t < H) (x : F.loss t r) (_y : F.loss t s)
    (eq : F.node t r = F.node t s) : F.stopKey H r = F.stopKey H s := by
  have lo : F.stop H r ≤ t := le_of_not_gt fun h =>
    x.2 (F.initial_segment h (F.at_stop H r).2.2)
  have common := F.common lt.le x.1 (F.from_live x.1 eq) lo
  have e := F.constant_stop common
  unfold stopKey
  rw [common,e]

theorem stop_bound (H : ℕ) :
    (F.nonroots H).card ≤ ∑ t ∈ range H, (F.losses t).card := by
  let S := fun t => (univ.filter fun r => F.loss t r).image (F.stopKey H)
  have sub : F.nonroots H ⊆ (range H).biUnion S := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,h⟩ := F.lost_once (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨t,mem_range.mpr ht,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  refine sum_le_sum fun t ht => ?_
  have pick (a : ↥(S t)) : ∃ r, F.loss t r ∧ F.stopKey H r = a.val := by
    obtain ⟨r,hr,h⟩ := mem_image.mp a.property
    exact ⟨_,(mem_filter.mp hr).2,h⟩
  choose r hr eq using pick
  let send : ↥(S t) → ↥(F.losses t) := fun a =>
    ⟨F.node t (r a),mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hr a⟩)⟩
  have inj : Function.Injective send := by
    intro a b e
    exact Subtype.ext ((eq a).symm.trans ((F.same_stop_loss (mem_range.mp ht) (hr a) (hr b)
      (congrArg Subtype.val e)).trans (eq b)))
  simpa using Fintype.card_le_of_injective send inj

def endpoints (x : StopKey) :=
  (F.key x.1 false x.2.1.2,F.key x.1 true x.2.2.2)

theorem support (H : ℕ) (r : R) :
    let e := F.endpoints (F.stopKey H r)
    rank e.1 ≤ rank e.2 ∧ Climb ps (F.input r).1 e.1 ∧ Climb ps e.2 (F.input r).2 := by
  obtain ⟨i,j,eq,le⟩ := (F.at_stop H r).2.2
  have c := F.paths eq
  simp only [node,← F.project] at eq
  have recover (x : Tag) (a : ℕ) (e : active x = some a) : x.2 = a := by
    unfold active at e
    split at e
    · exact Option.some.inj e
    · contradiction
  simp only [endpoints,stopKey,pairAt,recover _ _ (Prod.mk.inj eq).1,
    recover _ _ (Prod.mk.inj eq).2]
  exact ⟨le,c⟩

variable [DecidableEq V]
def bridges (H : ℕ) : Edges V :=
  ((F.nonroots H).image F.endpoints).filter fun e => e.1 ≠ e.2
def result (H : ℕ) (roots : List V) := ps.toFinset ∪ chain roots ∪ F.bridges H

theorem result_size (H : ℕ) (roots : List V) :
    (F.result H roots).card ≤ ps.length + (roots.length-1) + ∑ t ∈ range H, (F.losses t).card :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) (chain_size _)))
    ((card_filter_le _ _).trans (card_image_le.trans (F.stop_bound _))))

theorem increasing_result {roots : List V} (sorted : roots.Pairwise fun a b => rank a < rank b)
    (inj : Function.Injective rank) (H : ℕ) : Increasing rank (F.result H roots) := by
  intro x y e
  rcases mem_union.mp e with h | h
  · exact (mem_union.mp h).elim (fun e => F.strict x y (List.mem_toFinset.mp e))
      (fun e => chain_increasing sorted _ _ e)
  obtain ⟨mem,ne⟩ := mem_filter.mp h
  obtain ⟨a,ha,eq⟩ := mem_image.mp mem
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  have le := (F.support H r).1
  rw [eq] at le
  exact lt_of_le_of_ne le (fun h => ne (inj h))

theorem route {H : ℕ} {roots : List V} (sorted : roots.Pairwise fun a b => rank a < rank b)
    (inj : Function.Injective rank)
    (final : ∀ r, F.valid H r → (F.endpoints (F.stopKey H r)).1 ∈ roots ∧
      (F.endpoints (F.stopKey H r)).2 ∈ roots) (r : R) :
    Relation.TransGen (edge (F.result H roots)) (F.input r).1 (F.input r).2 := by
  let e := F.endpoints (F.stopKey H r)
  obtain ⟨le,a,b⟩ := F.support H r
  have par : ∀ x y, (x,y) ∈ ps → edge (F.result H roots) x y := fun _ _ h =>
    mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr h))
  suffices h : Relation.ReflTransGen (edge (F.result H roots)) e.1 e.2 from
    (Relation.reflTransGen_iff_eq_or_transGen.mp
      ((a.reach par).trans (h.trans (b.reach par)))).resolve_left
      (fun eq => (F.increasing r).ne (congrArg rank eq.symm))
  by_cases same : e.1 = e.2
  · rw [same]
  by_cases good : F.valid H r
  · obtain ⟨hl,hr⟩ := final r good
    have lt := lt_of_le_of_ne le (fun he => same (inj he))
    exact (Relation.TransGen.mono (fun _ _ h => mem_union_left _ (mem_union_right _ h))
      (chain_reach sorted hl hr lt)).to_reflTransGen
  · apply Relation.ReflTransGen.single
    exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ r,good⟩)),same⟩)

end
end Dag.Compression.Merges
