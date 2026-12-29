import Dag.Joint

/-! Section 1. Comparison lower bound for a fixed composition.
We count only outputs achieved within the prescribed number of tests. -/
namespace Dag
open Finset Real

inductive Tree (V : Type*)
  | leaf (out : List (Finset V))
  | test (a b : V) (left right : Tree V)

namespace Tree
variable {V : Type*} [DecidableEq V]

def run (xs : List V) : Tree V → ℕ × List (Finset V)
  | .leaf out => (0, out)
  | .test x y l r =>
    let result := if xs.idxOf x < xs.idxOf y then l.run xs else r.run xs
    (result.1 + 1, result.2)

def shallow : Tree V → ℕ → Finset (List (Finset V))
  | .leaf out, _ => {out}
  | .test _ _ _ _, 0 => ∅
  | .test _ _ l r, k+1 => l.shallow k ∪ r.shallow k

theorem shallow_bound (t : Tree V) (k : ℕ) : (t.shallow k).card ≤ 2 ^ k := by
  induction t generalizing k with
  | leaf out => simp [shallow, Nat.one_le_pow]
  | test x y l r hl hr =>
    cases k with
    | zero => simp [shallow]
    | succ k =>
      rw [shallow, pow_succ, Nat.mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (hl k) (hr k))

theorem shallow_mem (t : Tree V) (xs : List V) (k : ℕ) (h : (t.run xs).1 ≤ k) :
    (t.run xs).2 ∈ t.shallow k := by
  induction t generalizing k with
  | leaf out => simp [shallow, run]
  | test x y l r hl hr =>
    cases k with
    | zero => simp [run] at h
    | succ k =>
      rw [shallow, mem_union, run]
      rw [run] at h
      split <;> rename_i hh
      · rw [if_pos hh] at h
        exact .inl (hl k (Nat.le_of_succ_le_succ h))
      · rw [if_neg hh] at h
        exact .inr (hr k (Nat.le_of_succ_le_succ h))

variable [Fintype V] {E : Graph V} {bs : List ℕ} {t : Tree V}

theorem bounded_comparisons
    (correct : ∀ xs, Extension E xs → (t.run xs).2 = cut bs xs)
    (k : ℕ) (bound : ∀ xs, Extension E xs → (t.run xs).1 ≤ k) :
    M E bs ≤ 2 ^ k := by
  apply le_trans _ (shallow_bound t k)
  apply card_le_card
  intro out ho
  obtain ⟨xs, he, rfl⟩ := mem_tables.mp ho
  rw [← correct xs he]
  exact shallow_mem t xs k (bound xs he)

theorem hard_extension (ha : Acyclic E)
    (correct : ∀ xs, Extension E xs → (t.run xs).2 = cut bs xs) :
    ∃ xs, Extension E xs ∧ L E bs ≤ ((t.run xs).1 : ℝ) := by
  obtain ⟨xs, he⟩ := (acyclic_iff_extension _).mp ha
  obtain ⟨ys, hy, maxCmp⟩ := exists_max_image (extensions E) (fun zs => (t.run zs).1)
    ⟨xs, mem_extensions.mpr he⟩
  refine ⟨ys, mem_extensions.mp hy, ?_⟩
  have bound := bounded_comparisons correct (t.run ys).1
    (fun zs hz => maxCmp zs (mem_extensions.mpr hz))
  have hl := logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (M_pos ha bs)) (Nat.cast_le (α := ℝ) |>.mpr bound)
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    show logb 2 2 = 1 from div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at hl
  exact hl

end Tree
end Dag
