import Dag.Budgets

/-! Finite expectations of the work and edge counts in the uncapped construction. -/
namespace Dag
open Finset
variable {Ω : Type*} [Fintype Ω]

theorem Law.mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) :
    μ.mean f ≤ μ.mean g := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nonneg _)

theorem Law.add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.mean (fun w => f w + g w) = μ.mean f + μ.mean g := by
  simp [mean,mul_add,sum_add_distrib]

theorem Law.scale (μ : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    μ.mean (fun w => a*f w) = a*μ.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Law.series (μ : Law Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.mean (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, μ.mean (f i) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem Law.const (μ : Law Ω) (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul,μ.total,one_mul]

namespace Compression
noncomputable section
/-- Counts are real embeddings of the two active counts and sample sizes.
Step-level means need no independence between different rounds. -/
structure Rounds (μ : Law Ω) (N : ℝ) (T : ℕ) where
  left : ℕ → Ω → ℝ
  right : ℕ → Ω → ℝ
  sampleR : ℕ → Ω → ℝ
  sampleL : ℕ → Ω → ℝ
  left0 : ∀ w, left 0 w ≤ 2*N
  right0 : ∀ w, right 0 w ≤ 2*N
  nonneg : ∀ t w, 0 ≤ left t w ∧ 0 ≤ right t w
  fewer : ∀ t < T, ∀ w, left (t+1) w ≤ left t w
  sampledR : ∀ t < T, μ.mean (sampleR t) * width t ≤ μ.mean (right t)
  sampledL : ∀ t < T, μ.mean (sampleL t) * width t ≤ μ.mean (left (t+1))
  blockedL : ∀ t < T, ∀ w, width t * left (t+1) w ≤ left t w + width t * sampleR t w
  blockedR : ∀ t < T, ∀ w, width t * right (t+1) w ≤ right t w + width t * sampleL t w

namespace Rounds
variable {μ : Law Ω} {N : ℝ} {T : ℕ} (s : Rounds μ N T)
def C (t : ℕ) := max (μ.mean (s.left t)) (μ.mean (s.right t))

theorem recurrence : Counts s.C N 0 T where
  start := max_le ((μ.mono s.left0).trans_eq (μ.const _)) ((μ.mono s.right0).trans_eq (μ.const _))
  pos t := (μ.mean_nonneg (fun w => (s.nonneg t w).1)).trans (le_max_left _ _)
  slack := le_rfl
  step := by
    intro t ht
    have l := μ.mono (s.blockedL t ht)
    have r := μ.mono (s.blockedR t ht)
    rw [Law.scale,Law.add,Law.scale] at l r
    exact alternating_counts (B := width t) (C := s.C t) (by linarith [width_low t])
      (le_max_left _ _) (le_max_right _ _) (μ.mono (s.fewer t ht))
      (s₁ := μ.mean (s.sampleR t)) (s₂ := μ.mean (s.sampleL t))
      (by simpa using s.sampledR t ht) (by simpa using s.sampledL t ht)
      (by linarith) (by linarith)

def work (w : Ω) := ∑ t ∈ range T,
  ((t:ℝ)+3)*(s.left t w + s.right t w + s.left (t+1) w + s.right t w)

theorem mean_work (hn : 0 < N) : μ.mean s.work < 36*N := by
  unfold work
  rw [Law.series μ _ (fun (t : ℕ) w => ((t:ℝ)+3) *
    (s.left t w + s.right t w + s.left (t+1) w + s.right t w))]
  apply lt_of_le_of_lt _ (expected_totals s.recurrence hn).1
  refine sum_le_sum fun t ht => ?_
  rw [Law.scale,Law.add,Law.add,Law.add]
  have hl : μ.mean (s.left t) ≤ s.C t := le_max_left _ _
  have hr : μ.mean (s.right t) ≤ s.C t := le_max_right _ _
  have h := μ.mono (s.fewer t (mem_range.mp ht))
  have hx := mul_le_mul_of_nonneg_left
    (show μ.mean (s.left t) + μ.mean (s.right t) + μ.mean (s.left (t+1)) +
      μ.mean (s.right t) ≤ 4*s.C t by linarith)
    (by positivity : 0 ≤ (t:ℝ)+3)
  linarith

theorem mean_losses (F : ℕ → Ω → ℝ) (hn : 0 < N)
    (step : ∀ t < T, μ.mean (F t) ≤ width t * (μ.mean (s.left t) + μ.mean (s.right t))) :
    μ.mean (fun w => ∑ t ∈ range T, F t w) ≤ 64*N := by
  rw [μ.series _ F]
  apply le_trans _ (expected_totals s.recurrence hn).2.2
  refine sum_le_sum fun t ht => (step t (mem_range.mp ht)).trans ?_
  have hl : μ.mean (s.left t) ≤ s.C t := le_max_left _ _
  have hr : μ.mean (s.right t) ≤ s.C t := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left (add_le_add hl hr) (by unfold width; positivity : 0 ≤ width t)]

theorem mean_output (F : ℕ → Ω → ℝ) (hn : 0 < N)
    (step : ∀ t < T, μ.mean (F t) ≤ width t * (μ.mean (s.left t) + μ.mean (s.right t)))
    (Q : Ω → ℝ) (count : ∀ w, Q w ≤
      (∑ t ∈ range T, (s.left t w + s.right t w)) +
        (s.left T w + s.right T w) + ∑ t ∈ range T, F t w) :
    μ.mean Q ≤ 74*N := by
  apply (μ.mono count).trans
  rw [Law.add,Law.add,Law.add,Law.series μ _ (fun t w => s.left t w + s.right t w)]
  have cost : (∑ t ∈ range T, μ.mean (fun w => s.left t w + s.right t w)) ≤ 16/3*N := by
    apply le_trans _ (expected_totals s.recurrence hn).2.1
    apply sum_le_sum
    intro t _
    rw [Law.add,two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h := s.recurrence
  have dec : ∀ t ≤ T, s.C t ≤ 2*N := by
    intro t ht
    induction t with
    | zero => exact h.start
    | succ t ih => linarith [h.quarter ht, ih (by omega)]
  have hl : μ.mean (s.left T) ≤ s.C T := le_max_left _ _
  have hr : μ.mean (s.right T) ≤ s.C T := le_max_right _ _
  linarith [s.mean_losses F hn step,dec T le_rfl]

end Rounds
end
end Compression
end Dag
