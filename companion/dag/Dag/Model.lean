import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Permutation
import Mathlib.Order.Extension.Linear
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic

/-! Section 1. Labels, positive reachability, extensions, and the image of a cut. -/

namespace Dag
open Relation Finset
variable {V : Type*}

abbrev Graph (V : Type*) := V → V → Prop

def Acyclic (E : Graph V) := ∀ x, ¬ TransGen E x x

theorem path_strict {E : Graph V} {r : V → ℕ}
    (h : ∀ x y, E x y → r x < r y) {x y : V} (p : TransGen E x y) :
    r x < r y := by
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact lt_trans ih (h _ _ e)

variable [Fintype V] [DecidableEq V]

/-- The index is zero based. The permutation clause rules out absent labels. -/
def Extension (E : Graph V) (xs : List V) : Prop :=
  xs.Perm univ.toList ∧ ∀ x y, E x y → xs.idxOf x < xs.idxOf y

variable {E : Graph V} {xs : List V}

theorem Extension.path (h : Extension E xs) {x y : V} (p : TransGen E x y) :
    xs.idxOf x < xs.idxOf y := path_strict h.2 p

theorem Extension.mem (h : Extension E xs) (x : V) : x ∈ xs :=
  h.1.mem_iff.mpr (by simp)

theorem Extension.nodup (h : Extension E xs) : xs.Nodup :=
  h.1.nodup_iff.mpr (nodup_toList _)

theorem Extension.length (h : Extension E xs) : xs.length = Fintype.card V :=
  h.1.length_eq.trans (by simp)

theorem Extension.ranked (h : Extension E xs) :
    xs.Pairwise (fun x y => xs.idxOf x < xs.idxOf y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.idxOf_getElem h.nodup, hij]

theorem acyclic_iff_extension (E : Graph V) :
    Acyclic E ↔ ∃ xs, Extension E xs := by
  classical
  constructor
  · intro h
    letI : IsPartialOrder V (ReflTransGen E) := {
      refl := fun _ => .refl
      trans := fun _ _ _ p q => p.trans q
      antisymm := by
        intro a b p q
        rcases reflTransGen_iff_eq_or_transGen.mp p with he | hp
        · exact he.symm
        rcases reflTransGen_iff_eq_or_transGen.mp q with he | hq
        · exact he
        exact (h a (hp.trans hq)).elim }
    obtain ⟨s, hs, incl⟩ := extend_partialOrder (ReflTransGen E)
    letI : IsLinearOrder V s := hs
    let ys := (univ : Finset V).sort s
    refine ⟨ys, sort_perm_toList s _, ?_⟩
    intro x y e
    have hx : ys.idxOf x < ys.length := List.idxOf_lt_length_iff.mpr (by simp [ys])
    have hy : ys.idxOf y < ys.length := List.idxOf_lt_length_iff.mpr (by simp [ys])
    have hxy : x ≠ y := by rintro rfl; exact h x (.single e)
    have hs' : ys.Pairwise s := sort_sorted s _
    by_contra! hle
    rcases hle.eq_or_lt with he | hl
    · apply hxy
      have hev : ys[ys.idxOf x] = ys[ys.idxOf y] := by simp only [he]
      exact (List.getElem_idxOf hx).symm.trans (hev.trans (List.getElem_idxOf hy))
    have hyx := List.pairwise_iff_getElem.mp hs' _ _ hy hx hl
    rw [List.getElem_idxOf hy, List.getElem_idxOf hx] at hyx
    exact hxy (antisymm (incl x y (.single e)) hyx)
  · rintro ⟨ys, h⟩ x p
    exact (lt_irrefl _ (h.path p))

/-- Only the equality test on labels is used when forming an output set. -/
def cut : List ℕ → List V → List (Finset V)
  | [], _ => []
  | b :: bs, ys => (ys.take b).toFinset :: cut bs (ys.drop b)

def Composition (n : ℕ) (bs : List ℕ) := (∀ b ∈ bs, 0 < b) ∧ bs.sum = n

noncomputable def extensions (E : Graph V) : Finset (List V) := by
  classical
  exact univ.toList.permutations.toFinset.filter (Extension E)

@[simp] theorem mem_extensions : xs ∈ extensions E ↔ Extension E xs := by
  classical
  simp only [extensions, mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

noncomputable def tables (E : Graph V) (bs : List ℕ) :=
  (extensions E).image (cut bs)

noncomputable def M (E : Graph V) (bs : List ℕ) := (tables E bs).card

theorem mem_tables {bs : List ℕ} {t : List (Finset V)} :
    t ∈ tables E bs ↔ ∃ ys, Extension E ys ∧ cut bs ys = t := by
  simp only [tables, mem_image, mem_extensions]

theorem M_pos (h : Acyclic E) (bs : List ℕ) : 0 < M E bs := by
  obtain ⟨ys, hy⟩ := (acyclic_iff_extension E).mp h
  exact card_pos.mpr ⟨_, mem_tables.mpr ⟨ys, hy, rfl⟩⟩

theorem M_le_factorial (E : Graph V) (bs : List ℕ) :
    M E bs ≤ (Fintype.card V).factorial := by
  classical
  unfold M tables extensions
  exact card_image_le.trans ((card_filter_le _ _).trans
    ((List.toFinset_card_le _).trans (by simp [List.length_permutations])))

end Dag
