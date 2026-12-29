import Dag.Fields

/-! The reverse trie, represented by its levels. Root and leaf pairs
are always kept. Every other retained node has at least two children. -/
namespace Dag.Compression.Merges
open Finset
noncomputable section
variable {V R : Type*} [Fintype R] {rank : V → ℕ} {ps : List (V × V)}
  (F : Merges R rank ps)

def level (t : ℕ) := univ.image (F.pairAt t)
def children (t : ℕ) (x : PairId) := (F.level t).filter fun y => F.ascend t y = x
def forks (t : ℕ) := (F.level (t+1)).filter fun x => 2 ≤ (F.children t x).card

theorem contains (t) (r : R) : F.pairAt t r ∈ F.level t := mem_image_of_mem _ (mem_univ _)
theorem child_mem (t) (r : R) :
    F.pairAt t r ∈ F.children t (F.pairAt (t+1) r) :=
  mem_filter.mpr ⟨F.contains _ _,(F.nextPair _ _).symm⟩

theorem fork_budget (t : ℕ) :
    (F.forks t).card + (F.level (t+1)).card ≤ (F.level t).card := by
  have maps : Set.MapsTo (F.ascend t) ↑(F.level t) ↑(F.level (t+1)) := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    rw [← F.nextPair];exact F.contains _ _
  calc
    _ = ∑ x ∈ F.level (t+1), ((if 2 ≤ (F.children t x).card then 1 else 0) + 1) := by
      rw [forks,card_filter,sum_add_distrib];simp
    _ ≤ ∑ x ∈ F.level (t+1), (F.children t x).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      have h := card_pos.mpr (show (F.children t (F.pairAt (t+1) r)).Nonempty from
        ⟨_,F.child_mem t r⟩)
      split <;> omega
    _ = _ := (card_eq_sum_card_fiberwise maps).symm

def retained (H : ℕ) : Finset (ℕ × PairId) :=
  ((F.level 0).image (0,·) ∪ (F.level H).image (H,·)) ∪
    (range H).biUnion fun t => (F.forks t).image (t+1,·)

theorem linear_trie (H : ℕ) : (F.retained H).card ≤ 2*Fintype.card R := by
  have aux (u : ℕ) : ∑ t ∈ range u, (F.forks t).card + (F.level u).card ≤ (F.level 0).card := by
    induction u with
    | zero => simp
    | succ t ih => rw [sum_range_succ];have := F.fork_budget t;omega
  have base : (F.level 0).card ≤ Fintype.card R := card_image_le.trans card_univ.le
  have b : ((range H).biUnion fun t => (F.forks t).image (t+1,·)).card ≤
      ∑ t ∈ range H, (F.forks t).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) b)
  have := aux H
  omega

theorem keep_zero (H : ℕ) (r : R) : (0,F.pairAt 0 r) ∈ F.retained H :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (F.contains _ _)))
theorem keep_end (H : ℕ) (r : R) : (H,F.pairAt H r) ∈ F.retained H :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (F.contains _ _)))

theorem unary {H t} (ht : t < H) {r s : R} (eq : F.pairAt (t+1) r = F.pairAt (t+1) s)
    (skip : (t+1,F.pairAt (t+1) r) ∉ F.retained H) : F.pairAt t r = F.pairAt t s := by
  have few : (F.children t (F.pairAt (t+1) r)).card ≤ 1 := by
    by_contra! h
    apply skip
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_range.mpr ht,
      mem_image_of_mem _ (mem_filter.mpr ⟨F.contains _ _,h⟩)⟩)
  exact card_le_one.mp few _ (F.child_mem _ _) _ (eq.symm ▸ F.child_mem _ s)

open scoped Classical

def available (H : ℕ) (r : R) :=
  (range (H+1)).filter fun t => (t,F.pairAt t r) ∈ F.retained H ∧ F.valid t r

def stop (H : ℕ) (r : R) := (F.available H r).max'
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),F.keep_zero H r,F.valid_zero _⟩⟩

theorem at_stop (H : ℕ) (r : R) : F.stop H r ≤ H ∧
    (F.stop H r,F.pairAt (F.stop H r) r) ∈ F.retained H ∧ F.valid (F.stop H r) r := by
  have h : F.stop H r ∈ F.available H r := max'_mem _ _
  exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),(mem_filter.mp h).2⟩

theorem latest {H t} {r : R} (le : t ≤ H) (keep : (t,F.pairAt t r) ∈ F.retained H)
    (valid : F.valid t r) : t ≤ F.stop H r :=
  le_max' _ _ (show t ∈ F.available H r from mem_filter.mpr ⟨mem_range.mpr (by omega),keep,valid⟩)

theorem root_iff (H) (r : R) : F.stop H r = H ↔ F.valid H r := by
  constructor
  · intro h; exact h ▸ (F.at_stop H r).2.2
  · exact fun h => le_antisymm (F.at_stop H r).1 (F.latest le_rfl (F.keep_end H r) h)

theorem constant_stop {H} {r s : R}
    (eq : F.pairAt (F.stop H r) r = F.pairAt (F.stop H r) s) :
    F.stop H r = F.stop H s := by
  obtain ⟨le,keep,v⟩ := F.at_stop H r
  have h := F.latest le (by rw [← eq];exact keep : (F.stop H r,F.pairAt (F.stop H r) s) ∈
    F.retained H) ((F.valid_eq eq).mp v)
  have next := F.forward h eq
  obtain ⟨le',keep',v'⟩ := F.at_stop H s
  exact le_antisymm h (F.latest le' (by rw [next];exact keep') ((F.valid_eq next).mpr v'))

/-- A validity test succeeds first at the highest retained valid node.
Descending through discarded unary nodes cannot separate two records. -/
theorem common {H t} {r s : R} (ht : t ≤ H) (v : F.valid t r)
    (eq : F.pairAt t r = F.pairAt t s) (lo : F.stop H r ≤ t) :
    F.pairAt (F.stop H r) r = F.pairAt (F.stop H r) s := by
  induction t with
  | zero => rwa [show F.stop H r = 0 by omega]
  | succ t ih =>
    rcases lo.eq_or_lt with e | l
    · rwa [e]
    have skip : (t+1,F.pairAt (t+1) r) ∉ F.retained H :=
      fun h => l.not_ge (F.latest ht h v)
    exact ih (by omega) (F.back v) (F.unary ht eq skip) (by omega)
end
end Dag.Compression.Merges
