import Dag.Joint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! Theorem 5. A finite order-statistic proof of the density summation. -/
namespace Dag.Scale
open Finset Real
noncomputable section
variable {α : Type*}

def Tail (T : Finset α) (δ : α → ℝ) (n Z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/8 →
    ((T.filter fun i => 2 * logb 2 (33 * Z) + 5 * logb 2 (1/ε) < δ i).card : ℝ)
      ≤ 9 * ε * n

theorem inv_ln : 1 / log 2 ≤ (29:ℝ)/20 := by
  rw [div_le_iff₀ (by positivity : 0 < log 2)]
  linarith [log_two_gt_d9]

theorem log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (logb 2 y - logb 2 x) ≤ (y - x) * (1 / log 2) := by
  rw [← logb_div hy.ne' hx.ne', logb, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h

private theorem increment {x : ℝ} (h : 0 ≤ x) :
    x * (logb 2 (x+1) - logb 2 x) ≤ 1 / log 2 := by
  rcases h.eq_or_lt with he | he
  · rw [← he, zero_mul]; positivity
  simpa using log_ratio he (show 0 < x+1 by linarith)

theorem order_sum (T : Finset α) (δ : α → ℝ) (A : ℝ)
    (upper : ∀ s ⊆ T, s.Nonempty → ∃ i ∈ s,
      δ i ≤ A - 5 * logb 2 s.card) :
    ∑ i ∈ T, δ i + 5 * T.card * logb 2 T.card ≤
      T.card * (A + 5 * (1 / log 2)) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i,hi,he⟩ := upper s (Subset.refl s) h
    have rest := ih _ (erase_ssubset hi)
      (fun t ht => upper t (ht.trans (erase_subset _ _)))
    have hcard : (s.card : ℝ) = (s.erase i).card + (1 : ℝ) := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [hcard] at he ⊢
    rw [← sum_erase_add _ _ hi]
    linarith [increment (Nat.cast_nonneg (α := ℝ) (s.erase i).card)]

private theorem logconst :
    2 * logb 2 33 + 5 * logb 2 (73/8) + 2 + 6 * (1 / log 2) ≤ 37 := by
  have h2 : logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have h32 : logb 2 32 = 5 := by
    rw [show (32:ℝ) = 2^5 by norm_num, logb_pow, h2]; norm_num
  have h8 : logb 2 8 = 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, logb_pow, h2]; norm_num
  linarith [log_ratio (by norm_num : (0:ℝ) < 32) (by norm_num : (0:ℝ) < 33),
    log_ratio (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 73/8), inv_ln]

theorem Tail.sum_bound {T : Finset α} {δ : α → ℝ} {n Z : ℝ}
    (tail : Tail T δ n Z) (hn : 0 < n) (ht : (T.card : ℝ) ≤ n) (hz : 1 ≤ Z) :
    (∑ i ∈ T, δ i) + (2 + 1 / log 2) * n ≤ 2 * n * logb 2 Z + 37 * n := by
  let A := 2 * logb 2 (33 * Z) + 5 * logb 2 (73/8 * n)
  have upper : ∀ s ⊆ T, s.Nonempty → ∃ i ∈ s, δ i ≤ A - 5 * logb 2 s.card := by
    intro s hs hne
    have hm : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hm' := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans ht
    let ε := (s.card : ℝ) / (73/8 * n)
    have ep : 0 < ε := by unfold ε; positivity
    have eu : ε ≤ 1/8 := by
      unfold ε
      rw [div_le_iff₀ (by positivity)]
      linarith
    have low := tail ε ep eu
    by_contra! hh
    have sub : s ⊆ T.filter (fun i => 2 * logb 2 (33 * Z) +
        5 * logb 2 (1/ε) < δ i) := by
      intro i hi
      refine mem_filter.mpr ⟨hs hi, ?_⟩
      rw [show 1/ε = 73/8 * n / s.card by unfold ε; field_simp,
        logb_div (by positivity) hm.ne']
      unfold A at hh
      linarith [hh i hi]
    have bad := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)).trans low
    have he : ε * (73/8 * n) = s.card := div_mul_cancel₀ _ (by positivity)
    linarith [mul_pos ep hn]
  have hs := order_sum T δ A upper
  have zp : 0 < Z := by linarith
  have ln : 0 ≤ logb 2 Z := logb_nonneg (by norm_num) hz
  have cmp : T.card * (logb 2 n - logb 2 T.card) ≤
      (n - T.card) * (1/log 2) := by
    rcases (Nat.cast_nonneg (α := ℝ) T.card).eq_or_lt with eq | lt
    · rw [← eq, zero_mul, sub_zero]; positivity
    exact log_ratio lt hn
  unfold A at hs
  rw [logb_mul (by norm_num) zp.ne', logb_mul (by norm_num) hn.ne'] at hs
  have cost := mul_le_mul_of_nonneg_left logconst (Nat.cast_nonneg (α := ℝ) T.card)
  have slack := mul_le_mul_of_nonneg_left inv_ln (sub_nonneg.mpr ht)
  have slack' := mul_le_mul_of_nonneg_right ht ln
  linarith

theorem assemble {T : Finset α} {δ : α → ℝ} {n L S : ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (ht : (T.card : ℝ) ≤ n)
    (count : S ≤ L + (∑ i ∈ T, δ i) + (2 + 1/log 2) * n)
    (tail : Tail T δ n (1 + L/n)) :
    S ≤ L + 2*n*logb 2 (1+L/n) + 37*n ∧ S ≤ 4*L + 37*n := by
  have hz : 1 ≤ 1 + L/n := le_add_of_nonneg_right (by positivity)
  have h := tail.sum_bound hn ht hz
  have hlog := log_ratio (show 0 < n by exact hn) (show 0 < n + L by positivity)
  rw [← logb_div (by positivity) hn.ne', add_div, div_self hn.ne'] at hlog
  constructor <;> linarith [mul_le_mul_of_nonneg_left inv_ln hL]
end
end Dag.Scale
