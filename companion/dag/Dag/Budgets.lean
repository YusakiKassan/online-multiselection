import Dag.Sampling
import Dag.Cells

/-! Appendix A. Accounting for blocking and the two half-steps of a round.
Round index t is zero based, so the first block width is 8. -/
namespace Dag.Compression
open Finset
noncomputable section

def blocks (B d : ℕ) := (d + B - 1) / B

theorem blocks_bound {ι : Type*} (active : Finset ℕ) (sample : Finset ι)
    (groups : ι → Finset ℕ) (sub : ∀ i ∈ sample, groups i ⊆ active)
    (dis : (↑sample : Set ι).PairwiseDisjoint groups) (B : ℕ) :
    (∑ i ∈ sample, blocks B (groups i).card) * B ≤ active.card + sample.card * B := by
  have hu : sample.biUnion groups ⊆ active := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact sub _ hi h
  have h := card_le_card hu
  rw [card_biUnion dis] at h
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ sample, ((groups i).card + B) := by
      apply sum_le_sum
      intro i _
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    _ ≤ _ := by rw [sum_add_distrib,sum_const,smul_eq_mul]; omega

def width (t : ℕ) : ℝ := 2^(t+3)

theorem width_step (t : ℕ) : width (t+1) = width t * 2 := by
  unfold width
  rw [show t+1+3 = t+3+1 by omega,pow_succ]

theorem width_low (t : ℕ) : 8 ≤ width t := by
  induction t with
  | zero => norm_num [width]
  | succ t ih => rw [width_step]; linarith

/-- The two applications may use different histories. C bounds each side
separately. The new left count cannot exceed the old one. -/
theorem alternating_counts {B C l r l' r' s₁ s₂ u : ℝ}
    (bp : 0 < B) (hl : l ≤ C) (hr : r ≤ C) (mono : l' ≤ l)
    (sample₁ : s₁ * B ≤ r + u * B) (sample₂ : s₂ * B ≤ l' + u * B)
    (left : l' * B ≤ l + s₁ * B) (right : r' * B ≤ r + s₂ * B) :
    max l' r' ≤ 2*C/B + u := by
  apply (mul_le_mul_iff_left₀ bp).mp
  rw [add_mul, div_mul_cancel₀ _ bp.ne',max_mul_of_nonneg _ _ bp.le]
  exact max_le (by linarith) (by linarith)

def potential (t : ℕ) : ℝ := 16/3 * ((t:ℝ)+3) + 16/9

/-- A common numerical lemma. For means C is the larger of the two means,
and u is zero. For simultaneous deterministic estimates u is the slack. -/
structure Counts (C : ℕ → ℝ) (N u : ℝ) (T : ℕ) : Prop where
  start : C 0 ≤ 2*N
  pos : ∀ t, 0 ≤ C t
  slack : 0 ≤ u
  step : ∀ t < T, C (t+1) ≤ 2*C t / width t + u

variable {C : ℕ → ℝ} {N u : ℝ} {T : ℕ}

theorem Counts.quarter (h : Counts C N u T) {t : ℕ} (ht : t < T) :
    C (t+1) ≤ C t/4 + u := by
  have hp : 0 < width t := by linarith [width_low t]
  apply (h.step t ht).trans
  apply add_le_add_right
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left (width_low t) (h.pos t)]

theorem telescope (a p e : ℕ → ℝ) (stop : ℕ)
    (step : ∀ t < stop, a t + p (t+1) ≤ p t + e t)
    (last : 0 ≤ p stop) :
    ∑ t ∈ range stop, a t ≤ p 0 + ∑ t ∈ range stop, e t := by
  have h := sum_le_sum (s := range stop) fun t ht => step t (mem_range.mp ht)
  rw [sum_add_distrib,sum_add_distrib] at h
  have eq := sum_range_succ' p stop
  rw [sum_range_succ] at eq
  linarith

theorem Counts.work (h : Counts C N u T) :
    ∑ t ∈ range T, 4*((t:ℝ)+3)*C t ≤
      320/9*N + ∑ t ∈ range T, potential (t+1)*u := by
  have step (t) (ht : t < T) :
      4*((t:ℝ)+3)*C t + potential (t+1)*C (t+1) ≤
        potential t * C t + potential (t+1)*u := by
    have hq := mul_le_mul_of_nonneg_left (h.quarter ht)
      (by unfold potential; positivity : 0 ≤ potential (t+1))
    unfold potential at *
    push_cast at *
    linarith
  apply (telescope _ (fun t => potential t*C t) _ T step
    (mul_nonneg (by unfold potential; positivity) (h.pos _))).trans
  apply add_le_add_right
  unfold potential
  push_cast
  linarith [h.start]

theorem Counts.links (h : Counts C N u T) :
    ∑ t ∈ range T, 2*C t ≤ 16/3*N + (T:ℝ)*(8/3*u) := by
  have step (t) (ht : t < T) :
      2*C t + 8/3*C (t+1) ≤ 8/3*C t + 8/3*u := by linarith [h.quarter ht]
  have aux := telescope (fun t => 2*C t) (fun t => 8/3*C t) (fun _ => 8/3*u)
    T step (mul_nonneg (by norm_num) (h.pos _))
  rw [sum_const,card_range,nsmul_eq_mul] at aux
  linarith [h.start]

theorem Counts.lost (h : Counts C N u T) :
    ∑ t ∈ range T, 2*(width t*C t + u) ≤
      64*N + ∑ t ∈ range T, (2 + 8*width t)*u := by
  have step (t) (ht : t < T) :
      2*(width t*C t + u) + 4*width (t+1)*C (t+1) ≤
        4*width t*C t + (2+8*width t)*u := by
    have hp : 0 < width t := by linarith [width_low t]
    have h1 := mul_le_mul_of_nonneg_right (h.step t ht) hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h1
    rw [width_step]
    linarith [mul_le_mul_of_nonneg_right (width_low t) (h.pos t)]
  have hlast := mul_nonneg (show 0 ≤ 4*width T by unfold width; positivity) (h.pos T)
  apply (telescope (fun t => 2*(width t*C t+u)) (fun t => 4*width t*C t)
    (fun t => (2+8*width t)*u) T step hlast).trans
  have z : width 0 = 8 := by norm_num [width]
  rw [z]
  linarith [h.start]

theorem scan (E u : ℝ) (he : 0 ≤ E) (T : ℕ) :
    ∑ t ∈ range T, 2*((t:ℝ)+1)*(E/width t + u) ≤
      E + ∑ t ∈ range T, 2*((t:ℝ)+1)*u := by
  let p := fun t : ℕ => 4*E*((t:ℝ)+2)/width t
  have step (t) (_ : t < T) :
      2*((t:ℝ)+1)*(E/width t+u) + p (t+1) ≤ p t + 2*((t:ℝ)+1)*u := by
    have hp : 0 < width t := by linarith [width_low t]
    unfold p
    rw [width_step]
    push_cast
    apply le_of_eq
    field_simp
    ring
  have heq : p 0 = E := by norm_num [p,width]; ring
  apply (telescope (fun t => 2*((t:ℝ)+1)*(E/width t+u)) p
    (fun t => 2*((t:ℝ)+1)*u) T step (by unfold p width; positivity)).trans
  rw [heq]

/-- Leading constants for expected work, links, and losses of the uncapped run. -/
theorem expected_totals (h : Counts C N 0 T) (hn : 0 < N) :
    (∑ t ∈ range T, 4*((t:ℝ)+3)*C t) < 36*N ∧
    (∑ t ∈ range T, 2*C t) ≤ 16/3*N ∧
    (∑ t ∈ range T, 2*width t*C t) ≤ 64*N := by
  have hw := h.work
  have hl := h.links
  have hf := h.lost
  simp only [mul_zero,add_zero,sum_const_zero,mul_assoc] at hw hl hf ⊢
  exact ⟨by linarith,hl,hf⟩
end
end Dag.Compression
