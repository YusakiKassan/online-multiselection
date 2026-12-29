import Dag.LossTail

/-! Appendix A. Conditional estimates for S, Z and F, averaged
over all histories by refreshing a single half-step. -/
namespace Dag.Compression
open Finset Real
open scoped Classical
noncomputable section
variable {V R Ω : Type*} [Fintype Ω] [DecidableEq Ω] {rank : V → ℕ}
  {edges : Ω → List (V × V)} {μ : Law Ω} {F : ∀ w, Merges R rank (edges w)}
  {t j : ℕ} {active poolSize next sample scan : Ω → ℝ} {N E J u : ℝ}

def exceptionSet (p : Ω → Prop) := univ.filter p
def risk (N J u : ℝ) := exp (-(u^2/(4*N*J^4)))

omit [DecidableEq Ω] in
theorem indicator (μ : Law Ω) (p : Ω → Prop) :
    μ.mass (exceptionSet p) = μ.mean (fun w => if p w then 1 else 0) := by
  simp only [exceptionSet, Law.mean,Law.mass,mul_ite,mul_one,mul_zero,sum_filter]

namespace Half
variable (s : Half μ F t j active poolSize next sample)

structure Lists (s : Half μ F t j active poolSize next sample)
    (N E J : ℝ) (scan : Ω → ℝ) where
  length : Ω → ℕ → ℝ
  total : ∀ w, ∑ i ∈ s.pool w, length w i ≤ E
  bounded : ∀ w i, i ∈ s.pool w → 0 ≤ length w i ∧ length w i ≤ J
  scanned : ∀ w x, scan (s.redraw w x) = Coins.scan x (length w)
  few : ∀ w, ((s.pool w).card:ℝ) ≤ 2*N
  left : ∀ w x, active (s.redraw w x) = active w
  right : ∀ w x, poolSize (s.redraw w x) = poolSize w
  degree : ∀ w a, a ∈ (s.N w).active → (((s.N w).degree a):ℝ) ≤ J
  incident : ∀ w i, i ∈ s.pool w → ((Coins.adj (s.N w) i).card:ℝ) ≤ J

variable {s} (L : s.Lists N E J scan)
include L in
theorem deviation (hn : 0 < N) (hj : 1 ≤ J) (hu : 0 < u)
    (X base : Ω → ℝ)
    (g : ∀ w, Coins.Tape (s.pool w) (draws t) → ℝ)
    (dom : ∀ w x, X (s.redraw w x) ≤ g w x)
    (avg : ∀ w x, (Coins.law (s.pool w) (draws t)).mean (g w) ≤ base (s.redraw w x))
    (bd : ∀ w, Coins.Local (g w) (J^2)) :
    μ.mass (exceptionSet fun w => base w + u < X w) ≤ risk N J u := by
  rw [indicator,s.average]
  apply le_trans _ (μ.const (risk N J u)).le
  refine μ.mono fun w => ?_
  have h := Coins.tail (g w) hn hj hu (L.few w) (bd w)
  rw [← show exceptionSet (fun y => (Coins.law (s.pool w) (draws t)).mean (g w)+u < g w y) =
    univ.filter (fun y => (Coins.law (s.pool w) (draws t)).mean (g w)+u < g w y) from rfl,
    indicator] at h
  apply le_trans _ h
  apply Law.mono
  intro x
  split_ifs <;> first | exact le_rfl | norm_num
  all_goals linarith [dom w x,avg w x]

variable [Fintype R]

def good (_s : Half μ F t j active poolSize next sample) (E u : ℝ) (scan : Ω → ℝ)
    (w : Ω) : Prop :=
  sample w ≤ poolSize w/width t + u ∧ scan w ≤ E/width t + u ∧
    (((F w).losses j).card:ℝ) ≤ active w*width t+u

include L in
theorem three_rows (hn : 0 < N) (hj : 1 ≤ J) (hu : 0 < u) :
    μ.mass (exceptionSet fun w => ¬ s.good E u scan w) ≤ 3*risk N J u := by
  let a := exceptionSet fun w => poolSize w/width t+u < sample w
  let b := exceptionSet fun w => E/width t+u < scan w
  let c := exceptionSet fun w => active w*width t+u < ((F w).losses j).card
  have jp : J ≤ J^2 := by nlinarith
  have A : μ.mass a ≤ risk N J u := by
    apply deviation L hn hj hu sample (fun w => poolSize w/width t)
      (fun w x => (((s.pool w).filter (fun i => Coins.draw x i)).card:ℝ))
      (fun w x => (s.sampled w x).le)
    · intro w x
      rw [Coins.sampled_count,L.right,s.other,draws_width]
    intro w
    have h := Coins.local_scan (B := draws t) (pool := s.pool w) (fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => hj.trans jp)
    simpa [Coins.scan] using h
  have B : μ.mass b ≤ risk N J u := by
    apply deviation L hn hj hu scan (fun _ => E/width t) (fun w x => Coins.scan x (L.length w))
      (fun w x => (L.scanned w x).le)
    · intro w _
      unfold Coins.scan
      rw [Coins.weighted,draws_width]
      exact div_le_div_of_nonneg_right (L.total w) (by unfold width;positivity)
    exact fun w => Coins.local_scan _ (fun i hi => (L.bounded w i hi).1)
      (fun i hi => (L.bounded w i hi).2.trans jp)
  have C : μ.mass c ≤ risk N J u := by
    apply deviation L hn hj hu (fun w => (((F w).losses j).card:ℝ)) (fun w => active w*width t)
      (fun w => Coins.burden (s.N w))
    · intro w x
      unfold Coins.burden
      exact_mod_cast (s.choice w x).loss_bound
    · intro w x
      rw [L.left,s.current,← draws_width]
      exact Coins.burden_mean _ (s.inside w)
    exact fun w => Coins.local_burden _ hj (L.degree w) (L.incident w)
  have e : (exceptionSet fun w => ¬ s.good E u scan w) = a ∪ b ∪ c := by
    ext w
    simp only [exceptionSet,good,a,b,c,mem_filter,mem_univ,true_and,mem_union,
      ← not_lt]
    tauto
  rw [e]
  linarith [Windows.union_bound μ a b,Windows.union_bound μ (a ∪ b) c]
end Half
end
end Dag.Compression
