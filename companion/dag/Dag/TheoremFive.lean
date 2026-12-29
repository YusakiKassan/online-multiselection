import Dag.WeakTail

/-! Theorem 5, from its original radius and successor hypotheses.
All ranks here are zero based. -/
namespace Dag.Scale
open Finset Real Grid Decoding Intervals
variable {V : Type*} [DecidableEq V] [Fintype V] {ref : List V}
  {E : Graph V} {bs : List ℕ} {d K : ℕ → ℕ} {A : Finset ℕ}

theorem joint_count (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (hn : 0 < Fintype.card V) (rad : Radii E ref A d K) :
    let S := ∑ i ∈ A, charge (d i) (width bs i) (K i)
    let n := (Fintype.card V:ℝ)
    S ≤ L E bs + 2*n*logb 2 (1+L E bs/n) + 37*n ∧ S ≤ 4*L E bs + 37*n := by
  let T := A.filter fun i => width bs i * (1+K i) < d i
  let l := (Fintype.card V).log2 + 1
  have ht : T ⊆ A := filter_subset _ _
  have fit : Dyadic.Fits l T d := {
    rank := fun i hi => (rad.real _ (ht hi)).trans (by rw [h.length];exact Nat.lt_log2_self)
    radius := fun i hi => ⟨(rad.left i (ht hi)).1,(rad.left i (ht hi)).2.1⟩ }
  let g := Dyadic.grid fit K
  have shape : g.Shape := Dyadic.shape fit K
  have data : ScaleData g d K := Dyadic.scales fit K
  have geo := geometry h rad ht data
  obtain ⟨c⟩ := encoding_exists h geo
  have card : g.T.card ≤ Fintype.card V := by
    rw [← card_range (Fintype.card V)]
    exact card_le_card fun i hi => mem_range.mpr ((rad.real _ (ht hi)).trans_eq h.length)
  have pad : g.axis.card ≤ 2*Fintype.card V := by
    change (range (2^l)).card ≤ _
    rw [card_range,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne')
  have small (i) (hi : i ∈ g.T) : width bs i < d i :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+K i)) (mem_filter.mp hi).2
  have bw (i) (hi : i ∈ A) : 0 < width bs i :=
    Weak.width_pos _ (by rw [hc.2,← h.length]; exact rad.real _ hi)
  have bin (i) (hi : i ∈ g.T) : (g.bin i:ℝ) ≤ logb 2 ((1+K i:ℕ):ℝ) := by
    have b := logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos (α := ℝ) |>.mpr (Nat.two_pow_pos (g.bin i)))
      (Nat.cast_le.mpr (data.bin i hi).1)
    rw [Nat.cast_pow,Nat.cast_ofNat,logb_pow,
      show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one] at b
    exact b
  have weak : g.Weak (Fintype.card V) (L E bs) := by
    intro m hm
    let F := g.T.filter fun i => m ≤ g.bin i
    have sub : F ⊆ A := (filter_subset _ _).trans ht
    have high (i) (hi : i ∈ F) : 2^m * width bs i ≤ d i := by
      obtain ⟨hi,le⟩ := mem_filter.mp hi
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) le).trans
        (data.bin i hi).1)).trans (mem_filter.mp hi).2.le
    have price := Weak.predecessor h hc rad hm F sub high ref.length le_rfl
      (fun i hi => rad.real i (sub hi))
    rw [List.take_length,root_tables h,h.length] at price
    exact price
  exact joint_bound h hc hn card pad A d K bw rfl data.len bin c weak
    (shape.toPrices h hc geo data small)
end Dag.Scale
