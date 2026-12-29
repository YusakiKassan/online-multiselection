import Dag.HalfTail

/-! Simultaneous control of all half-steps of one untruncated run. -/
namespace Dag.Compression
open Finset Real
noncomputable section
def shrink : ℕ → ℝ
  | 0 => 1
  | t+1 => shrink t * width t / 2

theorem shrink_pos (t) : 0 < shrink t := by
  induction t with
  | zero => rw [shrink];norm_num
  | succ t ih => rw [shrink];unfold width;positivity

theorem Counts.last {C : ℕ → ℝ} {N u : ℝ} {T : ℕ} (c : Counts C N u T) :
    C T ≤ 2*N/shrink T + 2*u := by
  suffices ∀ t ≤ T, C t ≤ 2*N/shrink t + 2*u from this T le_rfl
  intro t ht
  induction t with
  | zero => rw [shrink,div_one];linarith [c.start,c.slack]
  | succ t ih =>
    have wp : 0 < width t := by linarith [width_low t]
    have sp := shrink_pos t
    have eq : 2*N/shrink (t+1) = (2*N/shrink t)*2/width t := by rw [shrink];field_simp
    apply (c.step _ ht).trans
    rw [eq]
    suffices 2 * C t / width t - (2*N/shrink t)*2/width t ≤ u by linarith
    rw [← sub_div,div_le_iff₀ wp]
    linarith [ih (by omega),mul_le_mul_of_nonneg_right (width_low t) c.slack,c.slack]

namespace Process
variable {V R Ω : Type*} [Fintype Ω] [DecidableEq Ω] {rank : V → ℕ}
  {edges : Ω → List (V × V)} {μ : Law Ω} {N E J u : ℝ} {T : ℕ}
  {F : ∀ w, Merges R rank (edges w)}

structure Traces (p : Process μ F N T) (E J : ℝ) where
  lscan : ℕ → Ω → ℝ
  rscan : ℕ → Ω → ℝ
  even : ∀ t, ∀ ht : t < T, (p.even t ht).Lists N E J (lscan t)
  odd : ∀ t, ∀ ht : t < T, (p.odd t ht).Lists N E J (rscan t)

variable {p : Process μ F N T} (a : p.Traces E J)

def C (p : Process μ F N T) (w : Ω) (t : ℕ) := max (p.left t w) (p.right t w)
def Traces.volume (w : Ω) := ∑ t ∈ range T, ((t:ℝ)+1)*(a.lscan t w + a.rscan t w)

variable [Fintype R]
def Traces.good (u : ℝ) (w : Ω) (t : ℕ) : Prop :=
  ∀ ht : t < T, (p.even t ht).good E u (a.lscan t) w ∧
    (p.odd t ht).good E u (a.rscan t) w

def Traces.clear (u : ℝ) (w : Ω) := ∀ t < T, a.good u w t

theorem Traces.failure (hn : 0 < N) (hj : 1 ≤ J) (hu : 0 < u) :
    μ.mass (exceptionSet fun w => ¬ a.clear u w) ≤ 6*T*risk N J u := by
  classical
  let bad := fun t => exceptionSet fun w => ¬ a.good u w t
  have single (t) (ht : t < T) : μ.mass (bad t) ≤ 6*risk N J u := by
    let l := exceptionSet fun w => ¬ (p.even t ht).good E u (a.lscan t) w
    let r := exceptionSet fun w => ¬ (p.odd t ht).good E u (a.rscan t) w
    have e : bad t = l ∪ r := by
      ext w
      simp only [l,r,bad,exceptionSet,good,mem_filter,mem_univ,true_and,mem_union]
      simp [ht];tauto
    rw [e]
    have x : μ.mass l ≤ _ := Half.three_rows (a.even t ht) hn hj hu
    have y : μ.mass r ≤ _ := Half.three_rows (a.odd t ht) hn hj hu
    linarith [Windows.union_bound μ l r]
  have tree (j) (le : j ≤ T) : μ.mass ((range j).biUnion bad) ≤ 6*j*risk N J u := by
    induction j with
    | zero => simp [Law.mass]
    | succ j ih =>
      rw [range_add_one,biUnion_insert]
      push_cast
      linarith [Windows.union_bound μ (bad j) ((range j).biUnion bad),ih (by omega),single j le]
  have eq : (exceptionSet fun w => ¬ a.clear u w) = (range T).biUnion bad := by
    ext w
    simp [exceptionSet,clear,bad]
  rw [eq]
  exact tree _ le_rfl

variable {a} {w : Ω}
theorem Traces.counts (ok : a.clear u w) (hu : 0 ≤ u) : Counts (p.C w) N u T where
  start := max_le (p.left0 _) (p.right0 _)
  pos t := (p.nonneg t w).1.trans (le_max_left _ _)
  slack := hu
  step := by
    intro t ht
    obtain ⟨l,r⟩ := ok t ht ht
    have wp : 0 < width t := by linarith [width_low t]
    have one := mul_le_mul_of_nonneg_right l.1 wp.le
    have two := mul_le_mul_of_nonneg_right r.1 wp.le
    rw [add_mul,div_mul_cancel₀ _ wp.ne'] at one two
    exact alternating_counts wp (le_max_left _ _) (le_max_right _ _) ((p.even t ht).fewer w)
      one two (by linarith [(p.even t ht).blocked w]) (by linarith [(p.odd t ht).blocked w])

theorem Traces.loss_bound (ok : a.clear u w) (hu : 0 ≤ u) :
    ∑ t ∈ range T, lost F t w ≤ 64*N + ∑ t ∈ range T, (2+8*width t)*u := by
  apply le_trans _ (Traces.counts ok hu).lost
  refine sum_le_sum fun t ht => ?_
  obtain ⟨l,r⟩ := ok t (mem_range.mp ht) (mem_range.mp ht)
  have h : p.left t w + p.right t w ≤ 2*p.C w t := by
    rw [two_mul];exact add_le_add (le_max_left _ _) (le_max_right _ _)
  unfold lost
  linarith only [l.2.2,r.2.2,mul_le_mul_of_nonneg_left h
    (show 0 ≤ width t by unfold width;positivity)]

theorem Traces.work_bound (ok : a.clear u w) (hu : 0 ≤ u) :
    p.rounds.work w ≤ 320/9*N + ∑ t ∈ range T, potential (t+1)*u := by
  apply le_trans _ (Traces.counts ok hu).work
  refine sum_le_sum fun t ht => ?_
  have l : p.left t w ≤ p.C w t := le_max_left _ _
  have r : p.right t w ≤ p.C w t := le_max_right _ _
  change ((t:ℝ)+3)*(p.left t w + p.right t w + p.left (t+1) w + p.right t w) ≤ _
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [(p.even t (mem_range.mp ht)).fewer w]) (by positivity)

theorem Traces.scan_bound (ok : a.clear u w) (he : 0 ≤ E) :
    a.volume w ≤ E + ∑ t ∈ range T, 2*((t:ℝ)+1)*u := by
  apply le_trans _ (scan _ _ he T)
  refine sum_le_sum fun t ht => ?_
  obtain ⟨l,r⟩ := ok t (mem_range.mp ht) (mem_range.mp ht)
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [l.2.1,r.2.1]) (by positivity)
end Process
end
end Dag.Compression
