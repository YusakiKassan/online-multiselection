import Dag.Multiplicity

/-! From the three combinatorial inputs to the exact constants of Theorem 5. -/
namespace Dag.Scale.Grid
open Finset Real Decoding
variable {g : Grid ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {E : Graph V} {ref : List V} {bs : List ℕ}

private theorem two : logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem Encoding.log_bound (c : g.Encoding E ref) (h : Extension E ref)
    (hc : Composition (Fintype.card V) bs) (bw : ∀ i ∈ g.T, 0 < width bs i) :
    ∑ i ∈ g.T, (logb 2 (g.mult i) - 1/log 2) ≤ L E bs +
      (∑ i ∈ g.T, logb 2 (width bs i)) + ∑ i ∈ g.T, ((g.bin i:ℝ)+1) := by
  have h1 := M_pos ((acyclic_iff_extension E).mpr ⟨_,h⟩) bs
  have cnt := Nat.cast_le (α := ℝ) |>.mpr (c.bound h hc)
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr g.hist_pos) cnt
  have wp : 0 < ∏ i ∈ g.T, (width bs i : ℝ) :=
    prod_pos fun i hi => Nat.cast_pos.mpr (bw i hi)
  have powp : 0 < ∏ i ∈ g.T, (2:ℝ)^(g.bin i+1) := prod_pos fun _ _ => by positivity
  push_cast at hlog
  rw [logb_mul (by positivity) powp.ne',logb_mul (by positivity) wp.ne',
    logb_prod _ _ (fun i hi => (Nat.cast_pos.mpr (bw i hi)).ne'),
    logb_prod _ _ (fun _ _ => by positivity)] at hlog
  simp only [logb_pow, two, mul_one, Nat.cast_add, Nat.cast_one] at hlog
  exact g.hist_log.trans hlog

theorem local_charge {i d b K : ℕ} (hi : i ∈ g.T)
    (hb : 0 < b) (marked : b*(1+K) < d) (len : d ≤ 2*(g.cell i).card)
    (bin : (g.bin i:ℝ) ≤ logb 2 ((1+K:ℕ):ℝ)) :
    charge d b K ≤ (logb 2 (g.mult i) - 1/log 2) - logb 2 b -
      ((g.bin i:ℝ)+1) + g.delta i + (2 + 1/log 2) := by
  have hp : (0:ℝ) < ((b*(1+K):ℕ):ℝ) := by positivity
  have hd : 0 < d := by omega
  have hj : (0:ℝ) < (g.cell i).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,(g.assigned _ hi).2⟩)
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (g.mult_pos hi)
  have scale := logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr hd) (Nat.cast_le (α := ℝ) |>.mpr len)
  rw [Nat.cast_mul, Nat.cast_ofNat, logb_mul (by positivity) hj.ne',two] at scale
  have ratio : 1 ≤ (d:ℝ) / ((b*(1+K):ℕ):ℝ) :=
    (one_le_div hp).mpr (Nat.cast_le.mpr marked.le)
  unfold charge delta
  rw [max_eq_right (logb_nonneg (by norm_num) ratio),logb_div (by positivity) hp.ne',
    Nat.cast_mul, logb_mul (by positivity) (by positivity),← g.mult_eq,
    logb_div hj.ne' hm.ne']
  linarith

theorem Encoding.count (c : g.Encoding E ref) (h : Extension E ref)
    (hc : Composition (Fintype.card V) bs) (ht : g.T.card ≤ Fintype.card V)
    (A : Finset ℕ) (d K : ℕ → ℕ) (bw : ∀ i ∈ A, 0 < width bs i)
    (marks : g.T = A.filter fun i => width bs i * (1+K i) < d i)
    (len : ∀ i ∈ g.T, d i ≤ 2*(g.cell i).card)
    (bin : ∀ i ∈ g.T, (g.bin i:ℝ) ≤ logb 2 ((1+K i:ℕ):ℝ)) :
    (∑ i ∈ A, charge (d i) (width bs i) (K i)) ≤ L E bs + (∑ i ∈ g.T, g.delta i) +
      (2 + 1/log 2) * Fintype.card V := by
  have aux (i) (hi : i ∈ g.T) := mem_filter.mp (marks ▸ hi :
    i ∈ A.filter fun j => width bs j * (1+K j) < d j)
  have unmarked : ∑ i ∈ g.T, charge (d i) (width bs i) (K i) =
      ∑ i ∈ A, charge (d i) (width bs i) (K i) := by
    rw [marks]
    apply sum_filter_of_ne
    intro i hi hne
    by_contra! hle
    have hb := bw i hi
    have hp : (0:ℝ) < ((width bs i * (1 + K i) : ℕ):ℝ) := by positivity
    exact hne (max_eq_left (logb_nonpos (by norm_num) (by positivity)
      ((div_le_one hp).mpr (Nat.cast_le.mpr hle))))
  rw [← unmarked]
  have bound := c.log_bound h hc (fun i hi => bw i (aux _ hi).1)
  have loc := sum_le_sum (s := g.T) fun i hi => local_charge hi
    (bw i (aux _ hi).1) (aux _ hi).2 (len i hi) (bin i hi)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul] at loc
  have extra := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht)
    (by positivity : 0 ≤ 2 + 1/log 2)
  linarith

theorem joint_bound (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (hn : 0 < Fintype.card V) (ht : g.T.card ≤ Fintype.card V)
    (pad : g.axis.card ≤ 2 * Fintype.card V)
    (A : Finset ℕ) (d K : ℕ → ℕ) (bw : ∀ i ∈ A, 0 < width bs i)
    (marks : g.T = A.filter fun i => width bs i * (1+K i) < d i)
    (len : ∀ i ∈ g.T, d i ≤ 2*(g.cell i).card)
    (bin : ∀ i ∈ g.T, (g.bin i:ℝ) ≤ logb 2 ((1+K i:ℕ):ℝ))
    (c : g.Encoding E ref) (weak : g.Weak (Fintype.card V) (L E bs))
    (P : g.Prices (L E bs)) :
    let S := ∑ i ∈ A, charge (d i) (width bs i) (K i)
    let n := (Fintype.card V:ℝ)
    S ≤ L E bs + 2*n*logb 2 (1+L E bs/n) + 37*n ∧ S ≤ 4*L E bs + 37*n :=
  joint P weak (Nat.cast_pos.mpr hn) (L_nonneg ((acyclic_iff_extension _).mpr ⟨_,h⟩) bs)
    (by exact_mod_cast pad) (Nat.cast_le.mpr ht) (c.count h hc ht A d K bw marks len bin)

end Dag.Scale.Grid
