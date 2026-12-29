import Dag.Refresh

/-! Appendix A. Link the two refreshed half-steps, compressed arcs
and the lengths of the actual emitted lists. -/
namespace Dag.Compression
open Finset
noncomputable section
variable {V R Ω : Type*} [Fintype Ω] [DecidableEq Ω] {rank : V → ℕ}
  {edges : Ω → List (V × V)} {μ : Law Ω} {N : ℝ} {T : ℕ}
  {F : ∀ w, Merges R rank (edges w)}

structure Process (μ : Law Ω) (F : ∀ w, Merges R rank (edges w)) (N : ℝ) (T : ℕ) where
  left : ℕ → Ω → ℝ
  right : ℕ → Ω → ℝ
  sampleR : ℕ → Ω → ℝ
  sampleL : ℕ → Ω → ℝ
  left0 : ∀ w, left 0 w ≤ 2*N
  right0 : ∀ w, right 0 w ≤ 2*N
  nonneg : ∀ t w, 0 ≤ left t w ∧ 0 ≤ right t w
  even : ∀ t < T, Half μ F t (2*t) (left t) (right t) (left (t+1)) (sampleR t)
  odd : ∀ t < T, Half μ F t (2*t+1) (right t) (left (t+1)) (right (t+1)) (sampleL t)

namespace Process
variable (p : Process μ F N T)

def rounds : Rounds μ N T where
  left := p.left
  right := p.right
  sampleR := p.sampleR
  sampleL := p.sampleL
  left0 := p.left0
  right0 := p.right0
  nonneg := p.nonneg
  fewer t ht := (p.even t ht).fewer
  sampledR t ht := (p.even t ht).sample_mean.le
  sampledL t ht := (p.odd t ht).sample_mean.le
  blockedL t ht := (p.even t ht).blocked
  blockedR t ht := (p.odd t ht).blocked

variable [Fintype R]
def lost (F : ∀ w, Merges R rank (edges w)) (t : ℕ) (w : Ω) : ℝ :=
  (((F w).losses (2*t)).card : ℝ) + ((F w).losses (2*t+1)).card

theorem loss_step (t : ℕ) (ht : t < T) :
    μ.mean (lost F t) ≤ width t * (μ.mean (p.rounds.left t) + μ.mean (p.rounds.right t)) := by
  unfold lost
  rw [Law.add,mul_add]
  exact add_le_add (p.even t ht).losses (p.odd t ht).losses

omit [Fintype Ω] [DecidableEq Ω] in
theorem regroup (w : Ω) (k : ℕ) :
    ((∑ j ∈ range (2*k), ((F w).losses j).card : ℕ) : ℝ) =
      ∑ t ∈ range k, lost F t w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      Nat.cast_add,Nat.cast_add,ih,add_assoc]
    rfl

/-- The finite untruncated expectations need neither independence between
round counts nor expected-loss assumptions. -/
theorem bounds [DecidableEq V] (hn : 0 < N) (plan : Ω → Plan V) (roots : Ω → List V)
    (arcs : ∀ w, (F w).Arcs (plan w).stops (2*T))
    (links : ∀ w, ((edges w).length : ℝ) ≤ ∑ t ∈ range T, (p.left t w + p.right t w))
    (ends : ∀ w, ((roots w).length : ℝ) ≤ p.left T w + p.right T w) :
    μ.mean p.rounds.work < 36*N ∧
    μ.mean (fun w => ∑ t ∈ range T, lost F t w) ≤ 64*N ∧
    μ.mean (fun w => (((plan w).output (edges w) (roots w)).length : ℝ)) ≤ 74*N := by
  refine ⟨p.rounds.mean_work hn,p.rounds.mean_losses _ hn p.loss_step,
    p.rounds.mean_output _ hn p.loss_step _ ?_⟩
  intro w
  have h := Nat.cast_le (α := ℝ) |>.mpr (Merges.output_size (plan w) (roots w) (arcs w))
  rw [Nat.cast_add,Nat.cast_add,regroup] at h
  exact h.trans (add_le_add (add_le_add (links w)
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (ends w))) le_rfl)
end Process
end
end Dag.Compression
