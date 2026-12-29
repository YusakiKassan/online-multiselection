import Dag.Mean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Section 5, bounded differences. Exponential moments on a finite law. -/
namespace Dag
open Finset Real
noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem Law.sub (μ : Law Ω) (f g : Ω → ℝ) :
    μ.mean (fun w => f w - g w) = μ.mean f - μ.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem Law.congr (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w = g w) :
    μ.mean f = μ.mean g := by rw [funext h]

theorem Law.exp_step (μ : Law Ω) (X Y : Ω → ℝ) (d z : ℝ)
    (bd : ∀ w, |Y w - X w| ≤ d)
    (center : ∀ g : ℝ → ℝ, μ.mean (fun w => g (X w) * (Y w - X w)) = 0) :
    μ.mean (fun w => exp (z * Y w)) ≤ exp (z^2*d^2/2) * μ.mean (fun w => exp (z * X w)) := by
  have chord (x : ℝ) (hx : |x| ≤ d) :
      exp (z*x) ≤ exp (z^2*d^2/2) + sinh (z*d)/d*x := by
    rcases (abs_nonneg x).trans hx |>.eq_or_lt with hd | hd
    · subst d
      have : x = 0 := abs_nonpos_iff.mp hx
      simp [this]
    have pp := abs_le.mp hx
    let a := (d+x)/(2*d)
    let b := (d-x)/(2*d)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hab : a + b = 1 := by unfold a b; field_simp; ring
    have h := convexOn_exp.2 (Set.mem_univ (z*d)) (Set.mem_univ (-(z*d))) ha hb hab
    simp only [smul_eq_mul] at h
    rw [show a*(z*d) + b* -(z*d) = z*x by unfold a b; field_simp; ring] at h
    have hcos := cosh_le_exp_half_sq (z*d)
    rw [mul_pow] at hcos
    apply h.trans
    apply le_trans _ (add_le_add_right hcos _ : cosh (z*d) + sinh (z*d)/d*x ≤ _)
    apply le_of_eq
    unfold a b
    rw [sinh_eq,cosh_eq]
    field_simp
    ring
  let g := fun x => exp (z*x) * (sinh (z*d)/d)
  have he (w : Ω) : exp (z*Y w) ≤
      exp (z^2*d^2/2) * exp (z*X w) + g (X w)*(Y w-X w) := by
    have h := mul_le_mul_of_nonneg_left (chord _ (bd w)) (exp_pos (z*X w)).le
    rw [← exp_add, show z*X w + z*(Y w-X w) = z*Y w by ring] at h
    unfold g
    exact h.trans_eq (by ring)
  apply (μ.mono he).trans_eq
  rw [Law.add,center g,add_zero, Law.scale]

theorem Law.exp_iterate (μ : Law Ω) (X : ℕ → Ω → ℝ) (d : ℕ → ℝ) (k : ℕ) (z : ℝ)
    (zero : ∀ w, X 0 w = 0)
    (bd : ∀ j < k, ∀ w, |X (j+1) w - X j w| ≤ d j)
    (center : ∀ j < k, ∀ g : ℝ → ℝ, μ.mean (fun w => g (X j w) * (X (j+1) w - X j w)) = 0) :
    μ.mean (fun w => exp (z * X k w)) ≤ exp (z^2 * (∑ j ∈ range k, d j ^ 2) / 2) := by
  induction k with
  | zero =>
    simp only [zero,mul_zero,exp_zero,Law.const,range_zero,sum_empty,zero_div,le_refl]
  | succ k ih =>
    apply (μ.exp_step _ _ _ z (bd k (by omega)) (center k (by omega))).trans
    apply (mul_le_mul_of_nonneg_left
      (ih (fun j hj => bd j (by omega)) (fun j hj => center j (by omega))) (exp_pos _).le).trans
    rw [← exp_add,sum_range_succ]
    exact le_of_eq (congrArg exp (by ring))

theorem Law.concentration (μ : Law Ω) (X : ℕ → Ω → ℝ) (d : ℕ → ℝ) (k : ℕ)
    (zero : ∀ w, X 0 w = 0)
    (bd : ∀ j < k, ∀ w, |X (j+1) w - X j w| ≤ d j)
    (center : ∀ j < k, ∀ g : ℝ → ℝ, μ.mean (fun w => g (X j w) * (X (j+1) w - X j w)) = 0)
    {t D : ℝ} (ht : 0 < t) (hp : 0 < D) (hs : ∑ j ∈ range k, d j ^ 2 ≤ D) :
    μ.mass (univ.filter fun w => t < X k w) ≤ exp (-(t^2 / (2*D))) := by
  let z := t/D
  have zp : 0 < z := by unfold z; positivity
  have mgf := μ.exp_iterate X d k z zero bd center
  have ub : μ.mean (fun w => exp (z*X k w)) ≤ exp (z^2*D/2) :=
    mgf.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg z)]))
  have hl : μ.mass (univ.filter fun w => t < X k w) * exp (z*t) ≤
      μ.mean (fun w => exp (z*X k w)) := by
    rw [Law.mass, sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (f := fun w => μ.weight w * exp (z*X k w)) (filter_subset (fun w => t < X k w) univ)
      (fun w _ _ => mul_nonneg (μ.nonneg w) (exp_pos _).le))
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2.le zp.le)) (μ.nonneg w)
  apply ((le_div_iff₀ (exp_pos (z*t))).mpr (hl.trans ub)).trans
  rw [← exp_sub]
  apply le_of_eq
  congr 1
  unfold z
  field_simp
  ring
end
end Dag
