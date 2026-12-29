import Dag.BudgetEvent

/-! Use minimality of the stopping round to derive uniform bounds
on widths and incident records, including the zero-round case. -/
namespace Dag.Compression.Build
open Real Finset
noncomputable section
variable {V R Ω : Type*} {rank : V → ℕ} {h : ℝ} {T : ℕ}

theorem growth (t : ℕ) : (t:ℝ)+1 ≤ 2^t ∧ (2:ℝ)^t ≤ shrink t := by
  induction t with
  | zero => norm_num [shrink]
  | succ t ih =>
    rw [shrink,pow_succ]
    push_cast
    constructor
    · linarith [(Nat.cast_nonneg (α := ℝ) t)]
    · linarith [mul_le_mul_of_nonneg_left (width_low t) (shrink_pos t).le,shrink_pos t]

structure Minimal (T : ℕ) (h : ℝ) : Prop where
  one : 1 ≤ h
  done : h ≤ shrink T
  first : ∀ t < T, shrink t < h

namespace Minimal
variable (m : Minimal T h)
include m
theorem width_le {t : ℕ} (lt : t < T) : width t ≤ 8*h := by
  unfold width
  rw [pow_add]
  linarith [(growth t).2,m.first t lt]

theorem short : (T:ℝ) ≤ h := by
  cases T with
  | zero => norm_num; linarith [m.one]
  | succ t =>
    push_cast
    exact (growth t).1.trans ((growth t).2.trans (m.first t (by omega)).le)

theorem product : ((∏ t ∈ range T, draws t : ℕ) : ℝ) ≤ 8*h^3 := by
  have eq (n) : ((∏ t ∈ range n, draws t : ℕ) : ℝ) = (2:ℝ)^n * shrink n := by
    induction n with
    | zero => simp [shrink]
    | succ t ih => rw [prod_range_succ,Nat.cast_mul,ih,draws_width,pow_succ,shrink];ring
  rw [eq]
  have hp := m.one
  cases T with
  | zero =>
    norm_num [shrink]
    linarith [one_le_pow₀ (n := 3) hp]
  | succ t =>
    have lt := m.first t (by omega)
    have a : (2:ℝ)^(t+1) ≤ 2*h := by rw [pow_succ];linarith [(growth t).2]
    have b : shrink (t+1) ≤ 4*h^2 := by
      rw [shrink]
      linarith [mul_le_mul lt.le (m.width_le (t := t) (by omega)) (by linarith [width_low t])
        (by linarith)]
    apply le_trans (mul_le_mul a b (shrink_pos _).le (by linarith))
    exact le_of_eq (by ring)

theorem limit (p : Run R rank) (d : (p.D:ℝ) ≤ h) : (p.cap T:ℝ) ≤ 8*h^4 := by
  rw [Run.cap,Nat.cast_mul]
  apply le_trans (mul_le_mul d m.product (by positivity) (by linarith [m.one]))
  exact le_of_eq (by ring)
end Minimal

variable [Fintype R] [DecidableEq V] [Nonempty V] [Fintype V]
  [Fintype Ω] [DecidableEq Ω] {μ : Law Ω} {p : Ω → Run R rank}
theorem Experiment.four_caps (s : Experiment μ p T) {xs : List V} (nd : xs.Nodup)
    {x : ℝ} (xp : 0 < x) (eq : (Fintype.card V : ℝ) = x^3)
    (dense : Fintype.card V ≤ Fintype.card R) (m : Minimal T h)
    (d : ∀ w, ((p w).D:ℝ) ≤ h) (small : h^2 ≤ x)
    (budget : (6:ℝ)*T ≤ exp (x/(32768*h^16))) :
    μ.mass (exceptionSet fun w => ¬ s.pass xs h w) ≤ exp (-(x/(32768*h^16))) := by
  apply s.tail nd xp _ eq budget (fun w => m.limit _ (d w))
  refine ⟨by positivity,by exact_mod_cast dense,by positivity,m.one,m.short,m.done,?_,
    fun _ ht => m.width_le ht⟩
  rw [eq,pow_succ x 2]
  exact mul_le_mul_of_nonneg_left small (sq_nonneg x)
end
end Dag.Compression.Build
