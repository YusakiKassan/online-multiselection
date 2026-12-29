import Dag.Independent

/-! Section 9. Charge all potential first buffers simultaneously.
Index i means length i+1. Impossible windows may use the empty event. -/
namespace Dag.Windows
open Finset Real
noncomputable section

def weight (i : ℕ) : ℝ :=
  ((i:ℝ)+1)^2 * logb 2 (2*((i:ℝ)+1))

theorem weight_pos (i : ℕ) : 0 ≤ weight i := by
  apply mul_nonneg (sq_nonneg _)
  exact logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem weight_le (i : ℕ) : weight i ≤ 2*((i:ℝ)+1)^3 := by
  have h : 2 * ((i:ℝ)+1) ≤ 2 ^ (2*(i+1)) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2*(i+1))).le
  have he := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [logb_pow,show logb 2 2 = 1 from div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    mul_one] at he
  push_cast at he
  unfold weight
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg ((i:ℝ)+1))]

theorem local_cost (i : ℕ) {p D : ℝ} (hp : 0 ≤ p)
    (rare : p*((i:ℝ)+1)^8 ≤ D) :
    p * weight i ≤ 4*D*(1/((i:ℝ)+1) - 1/((i:ℝ)+2)) := by
  let s := (i:ℝ)+1
  have h : 1 ≤ s := by unfold s; simp
  have hs : 0 < s := by linarith
  have hs1 : 0 < s+1 := by linarith
  have hd : 1/((i:ℝ)+1) - 1/((i:ℝ)+2) = 1/(s*(s+1)) := by
    rw [show (i:ℝ)+2 = s+1 by unfold s; ring]
    change 1/s - 1/(s+1) = _
    field_simp
    ring
  rw [hd,mul_one_div, le_div_iff₀ (by positivity)]
  have hw : weight i ≤ 2*s^3 := weight_le i
  have h1 := mul_le_mul_of_nonneg_right (show s+1 ≤ 2*s by linarith)
    (show 0 ≤ 2*s^4 by positivity)
  have h2 : s^5 ≤ s^8 := pow_le_pow_right₀ h (by decide)
  have h3 : weight i * (s*(s+1)) ≤ 4*s^8 := by
    linarith [mul_le_mul_of_nonneg_right hw (mul_pos hs hs1).le]
  change p*s^8 ≤ D at rare
  linarith [mul_le_mul_of_nonneg_left h3 hp]

variable {Ω : Type*} [DecidableEq Ω]
abbrev Events (Ω : Type*) := ℕ → ℕ → Finset Ω

def bill (bad : Events Ω) (i j : ℕ) (w : Ω) : ℝ :=
  if w ∈ bad i j then weight i else 0

def Z (n K : ℕ) (bad : Events Ω) (w : Ω) :=
  ∑ i ∈ range K, ∑ j ∈ range n, bill bad i j w

theorem nonneg (n K : ℕ) (bad : Events Ω) (w : Ω) : 0 ≤ Z n K bad w :=
  sum_nonneg fun i _ => sum_nonneg fun _ _ => ite_nonneg (weight_pos i) le_rfl

variable [Fintype Ω] {n K : ℕ} {D : ℝ} {bad : Events Ω}

theorem mean_bill (μ : Law Ω) (i j : ℕ) :
    μ.mean (bill bad i j) = μ.mass (bad i j) * weight i := by
  simp only [Law.mean,bill,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,Law.mass,sum_mul]

theorem linear_mean (μ : Law Ω) (hd : 0 ≤ D)
    (rare : ∀ i < K, ∀ j < n, μ.mass (bad i j) * ((i:ℝ)+1)^8 ≤ D) :
    μ.mean (Z n K bad) ≤ 4*D*n := by
  let P := fun i : ℕ => 4*D*n / ((i:ℝ)+1)
  have hstep (i : ℕ) (hi : i < K) :
      (∑ j ∈ range n, μ.mean (bill bad i j)) + P (i+1) ≤ P i + 0 := by
    have bound := sum_le_card_nsmul (range n) (fun j => μ.mean (bill bad i j))
      (4*D*(1/((i:ℝ)+1) - 1/((i:ℝ)+2))) (by
        intro j hj
        dsimp only
        rw [mean_bill]
        exact local_cost i (sum_nonneg fun _ _ => μ.nonneg _) (rare i hi j (mem_range.mp hj)))
    rw [card_range,nsmul_eq_mul] at bound
    unfold P
    push_cast
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    rw [div_eq_mul_one_div _ ((i:ℝ)+1), div_eq_mul_one_div _ ((i:ℝ)+2)]
    linarith
  have h := Compression.telescope _ P (fun _ => 0) K hstep (by unfold P; positivity)
  simp only [P,Nat.cast_zero,zero_add,div_one,sum_const_zero,add_zero] at h
  unfold Z
  rw [Law.series μ (range K) (fun i w => ∑ j ∈ range n, bill bad i j w)]
  simp_rw [Law.series μ (range n) (bill bad _)]
  exact h

def changeBound (K : ℕ) (affected : ℕ → ℕ → Finset ℕ) (l : ℕ) :=
  ∑ i ∈ range K, ((affected l i).card : ℝ) * weight i

omit [Fintype Ω] in
theorem changes (affected : ℕ → ℕ → Finset ℕ) (l : ℕ) (x y : Ω)
    (agree : ∀ i < K, ∀ j < n, j ∉ affected l i → (x ∈ bad i j ↔ y ∈ bad i j)) :
    |Z n K bad x - Z n K bad y| ≤ changeBound K affected l := by
  unfold Z changeBound
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range n, (if j ∈ affected l i then weight i else 0) := by
      apply sum_le_sum
      intro j hj
      have hw := weight_pos i
      by_cases h : j ∈ affected l i
      · rw [if_pos h]
        unfold bill
        split_ifs <;> simp [abs_of_nonneg hw,hw]
      · rw [if_neg h]
        simp only [bill,agree i (mem_range.mp hi) j (mem_range.mp hj) h,sub_self,abs_zero,le_refl]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (weight_pos i)
      exact Nat.cast_le.mpr (card_le_card fun j hj => (mem_filter.mp hj).2)
end
end Dag.Windows
