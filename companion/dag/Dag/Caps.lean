import Dag.RoundsTail

/-! Explicit sufficient conditions for all four caps and their common
exceptional probability. The input E is the record count, with repetitions. -/
namespace Dag.Compression.Process
open Finset Real
noncomputable section
variable {V R Ω : Type*} [Fintype Ω] [DecidableEq Ω] {rank : V → ℕ}
  {edges : Ω → List (V × V)} {μ : Law Ω} {N E J u h : ℝ} {T : ℕ}
  {F : ∀ w, Merges R rank (edges w)} {p : Process μ F N T}
  {a : p.Traces E J} {w : Ω}

structure Large (N E u h : ℝ) (T : ℕ) : Prop where
  pos : 0 < N
  dense : N ≤ E
  slack : 0 < u
  height : 1 ≤ h
  few : (T:ℝ) ≤ h
  endAt : h ≤ shrink T
  small : u*h^2 ≤ N
  widths : ∀ t < T, width t ≤ 8*h

theorem Large.errors (l : Large N E u h T) (f : ℕ → ℝ) {c : ℝ}
    (pos : 0 ≤ c) (terms : ∀ t < T, f t ≤ c*h) :
    ∑ t ∈ range T, f t*u ≤ c*N := by
  have hp := l.slack
  have hh : 0 < h := by linarith [l.height]
  have m := sum_le_card_nsmul (range T) (fun t => f t*u) (c*h*u)
    (fun t ht => mul_le_mul_of_nonneg_right (terms _ (mem_range.mp ht)) hp.le)
  rw [card_range,nsmul_eq_mul] at m
  apply m.trans
  apply (mul_le_mul_of_nonneg_right l.few (by positivity)).trans
  linarith [mul_le_mul_of_nonneg_left l.small pos]

theorem Large.hu (l : Large N E u h T) : h*u ≤ N := by
  have hh := l.height
  have sh : h ≤ h^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left sh l.slack.le,l.small]

variable [Fintype R]
def rootCount (p : Process μ F N T) (w : Ω) := p.left T w + p.right T w

def charged (p : Process μ F N T) (w : Ω) :=
  (∑ t ∈ range T, (p.left t w + p.right t w)) + p.rootCount w + ∑ t ∈ range T, lost F t w

def Within (a : p.Traces E J) (h : ℝ) (w : Ω) :=
  p.rounds.work w ≤ 256*N ∧ a.volume w ≤ 64*E ∧
    h * p.rootCount w ≤ 64*N ∧ p.charged w ≤ 256*N

theorem caps (l : Large N E u h T) (ok : a.clear u w) : Within a h w := by
  have c := Traces.counts ok l.slack.le
  have hp := l.pos
  have he := l.dense
  have hh := l.height
  have hi := l.few
  have hu := l.slack
  have le (t : ℕ) (ht : t < T) : (t:ℝ)+1 ≤ h :=
    le_trans (by exact_mod_cast (show t+1 ≤ T from ht)) hi
  have work := l.errors (fun t => potential (t+1)) (by norm_num : (0:ℝ) ≤ 24) (by
    intro t ht; unfold potential;push_cast;linarith [le t ht])
  have vol := l.errors (fun t => 2*((t:ℝ)+1)) (by norm_num : (0:ℝ) ≤ 2)
    (by intro t ht;linarith [le t ht])
  have losses := l.errors (fun t => 2+8*width t) (by norm_num : (0:ℝ) ≤ 66)
    (by intro t ht;linarith [l.widths t ht])
  have roots : h*p.rootCount w ≤ 8*N := by
    have last := c.last
    have z := (div_le_div_of_nonneg_left (show 0 ≤ 2*N by positivity)
      (show 0 < h by linarith) l.endAt)
    have r : p.rootCount w ≤ 2*p.C w T := by
      rw [two_mul];exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have size : p.rootCount w ≤ 2*(2*N/h+2*u) := by linarith
    have mul := mul_le_mul_of_nonneg_left size (show 0 ≤ h by linarith)
    have eq : h*(2*N/h) = 2*N := mul_div_cancel₀ _ (by linarith)
    linarith [l.hu]
  have links : ∑ t ∈ range T, (p.left t w + p.right t w) ≤ 8*N := by
    apply le_trans _ (c.links.trans (show 16/3*N + (T:ℝ)*(8/3*u) ≤ 8*N by
      linarith [l.hu,mul_le_mul_of_nonneg_right hi hu.le]))
    exact sum_le_sum fun t _ => by
      rw [two_mul];exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have r0 : 0 ≤ p.rootCount w := add_nonneg (p.nonneg T w).1 (p.nonneg T w).2
  refine ⟨by linarith [Traces.work_bound ok hu.le],
    by linarith [Traces.scan_bound ok (hp.le.trans he)],by linarith,?_⟩
  unfold charged
  linarith [Traces.loss_bound ok hu.le,mul_le_mul_of_nonneg_right hh r0]

theorem caps_tail (l : Large N E u h T) (hj : 1 ≤ J) (a : p.Traces E J) :
    μ.mass (exceptionSet fun w => ¬ Within a h w) ≤ 6*T*risk N J u := by
  classical
  apply le_trans _ (a.failure l.pos hj l.slack)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => μ.nonneg i)
  intro w hw
  have mem (P : Ω → Prop) : w ∈ exceptionSet P ↔ P w := by simp [exceptionSet]
  exact (mem _).mpr fun ok => (mem _).mp hw (caps l ok)

/-- x is the positive cube root of N, u = x² and J = 8h⁴. -/
theorem exponential {x : ℝ} (xp : 0 < x) (l : Large N E (x^2) h T)
    (eq : N = x^3) (budget : (6:ℝ)*T ≤ exp (x/(32768*h^16)))
    (a : p.Traces E (8*h^4)) :
    μ.mass (exceptionSet fun w => ¬ Within a h w) ≤ exp (-(x/(32768*h^16))) := by
  have hp : 0 < h := by linarith [l.height]
  have j : 1 ≤ 8*h^4 := by linarith [one_le_pow₀ (n := 4) l.height]
  apply (caps_tail l j a).trans
  unfold risk
  apply (mul_le_mul_of_nonneg_right budget (exp_pos _).le).trans
  rw [← exp_add,eq]
  apply le_of_eq
  congr 1
  field_simp
  ring
end
end Dag.Compression.Process
