import Dag.ClockCost

/-! Proposition 7. Total rank charge across the batches. The structural
bounds on the actual tournament paths are kept separate from RAM costs. -/
namespace Dag.Clock
open Finset Real
noncomputable section

theorem level_bound {a b d l : ℕ} (ha : 0 < a) (hb : 0 < b)
    (newer : 2^l ≤ 3*(a+d)) :
    ((l-b.log2:ℕ):ℝ) ≤ 4 + logPlus a b + logPlus d a := by
  have h := exposure ha hb (by positivity : 0 < 2^l) newer
  have bp := Nat.cast_pos (α := ℝ) |>.mpr hb
  have z := logb_le_logb_of_le (b := 2) (by norm_num) bp
    (Nat.cast_le.mpr (Nat.lt_log2_self (n := b)).le)
  have aux := (le_max_right 0 (logb 2 (((2^l:ℕ):ℝ)/b))).trans h
  have two : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [logb_div (by positivity) bp.ne',Nat.cast_pow,Nat.cast_ofNat,logb_pow,two] at aux
  rw [Nat.cast_pow,Nat.cast_ofNat,logb_pow,two] at z
  push_cast at z
  rcases le_total b.log2 l with e | e
  · rw [Nat.cast_sub e];linarith
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero];unfold logPlus;positivity

variable {V : Type*}

theorem left_paths (s : Finset V) (age size exposed level : V → ℕ) (n : ℕ)
    (count : s.card ≤ n) (pos : ∀ i ∈ s, 0 < age i) (batch : ∀ i ∈ s, 0 < size i)
    (newer : ∀ i ∈ s, 2^(level i) ≤ 3*(age i+exposed i))
    (B : ℕ → ℕ) (t : V → ℕ) (T : ℕ) (total : ∑ j ∈ range T, B j = n)
    (prior : ∀ i ∈ s, t i < T ∧ exposed i = B (t i))
    (distinct : ∀ j ∈ range T, Set.InjOn age ↑(s.filter fun i => t i = j)) :
    (∑ i ∈ s, ((level i - (size i).log2 : ℕ):ℝ)) ≤
      6*n + ∑ i ∈ s, logPlus (age i) (size i) := by
  have extra : ∑ i ∈ s, logPlus (exposed i) (age i) ≤ (n:ℝ) * (1/log 2) := by
    rw [← sum_fiberwise_of_maps_to (g := t) (t := range T)
      (fun i hi => mem_range.mpr (prior i hi).1),← total,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun j hj => ?_
    apply le_trans _ (ages _ age (fun i hi => pos i (mem_filter.mp hi).1) (distinct j hj) (B j))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    rw [(prior i hi).2,e]
  have h := sum_le_sum (s := s) fun i hi => level_bound (pos i hi) (batch i hi) (newer i hi)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have low : 1/log 2 ≤ 2 := by linarith [Scale.inv_ln]
  linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) n),Nat.cast_le (α := ℝ) |>.mpr count]

theorem rank_total [DecidableEq V] (s : Timeline V) (all : Finset V) (T H n c : ℕ)
    (b q paths : ℕ → ℕ) (size : all.card ≤ n) (total : ∑ t ∈ range T, b t = n)
    (large : ∀ t ∈ range T, H+1 ≤ b t)
    (rank : ∀ t ∈ range T, q t ≤
      (b t + paths t + (s.chain all t).card + 34*H+1)*(c+1)) :
    ∑ t ∈ range T, q t ≤ (36*n + ∑ t ∈ range T, paths t)*(c+1) := by
  have h := sum_le_sum (s := range T) fun t ht => (rank t ht).trans
    (Nat.mul_le_mul_right (c+1) (show b t + paths t + (s.chain all t).card + 34*H+1 ≤
      35*b t + paths t + (s.chain all t).card by have := large t ht;omega))
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,← mul_sum,total] at h
  apply h.trans
  exact Nat.mul_le_mul_right _ (by have := s.total_chain all T;omega)

/-- Formula (10) for a cost unit with an explicit scale factor. -/
theorem accounting (n m z T c : ℕ) (q paths : ℕ → ℕ) (X Y cost : ℝ)
    (xp : 0 ≤ X) (yp : 0 ≤ Y)
    (rank : ∑ t ∈ range T, q t ≤ (36*n + ∑ t ∈ range T, paths t)*(c+1))
    (left right : ℝ)
    (union : ((∑ t ∈ range T, paths t : ℕ):ℝ) ≤ left + right)
    (l : left ≤ 40*n + 4*X) (r : right ≤ 17*n + 4*Y)
    (ops : cost ≤ n + (m:ℝ) + (z+1)*logb 2 (2*n) + ((∑ t ∈ range T, q t : ℕ):ℝ))
    (hn : 1 ≤ n) :
    cost ≤ 94*(c+1 : ℝ)*(n + (m:ℝ) + (z+1)*logb 2 (2*n) + X + Y) := by
  have rc := Nat.cast_le (α := ℝ) |>.mpr rank
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at rc
  have hl : 0 ≤ logb 2 (2*n) := logb_nonneg (by norm_num) (by
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
  have h := mul_le_mul_of_nonneg_right (union.trans (add_le_add l r))
    (by positivity : 0 ≤ (c:ℝ)+1)
  have hm : 0 ≤ (m:ℝ)+(z+1)*logb 2 (2*n) := by positivity
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hm,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c)
      (show 0 ≤ (n:ℝ)+90*(X+Y) by positivity),Nat.cast_nonneg (α := ℝ) n]
end
end Dag.Clock
