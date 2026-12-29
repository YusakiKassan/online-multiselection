import Dag.JointBound
import Mathlib.Data.Fintype.Perm

/-! Transfer coding between different scales. The slots occupied by descendants
of the original sources determine the whole assignment. -/
namespace Dag.Scale
open Finset Real
noncomputable section
abbrev Assignment (a : ℕ) := Equiv.Perm (Fin a)

structure Transfer (V T : Type*) (a : ℕ) where
  output : Assignment a → T
  seat : Assignment a → Fin a → V
  distinct : ∀ perm, Function.Injective (seat perm)
  descendants : Fin a → Finset V
  forward : ∀ perm i, seat perm (perm i) ∈ descendants i
  row : T → Fin a → Finset V
  belongs : ∀ perm i, seat perm i ∈ row (output perm) i

namespace Transfer
variable {V T : Type*} {a m w N : ℕ} (c : Transfer V T a)

def code (perm : Assignment a) := ((fun i => c.seat perm (perm i)), c.seat perm)

theorem decode : Function.Injective c.code := by
  intro perm σ e
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  apply Equiv.ext
  intro i
  apply c.distinct σ
  simpa only [h2] using congrFun h1 i

theorem card [Fintype T] (hm : ∀ i, (c.descendants i).card ≤ 2^m)
    (hw : ∀ t i, (c.row t i).card ≤ w) :
    a.factorial ≤ Fintype.card T * ((2^m)^a * w^a) := by
  classical
  have map : Set.MapsTo c.output (↑(univ : Finset (Assignment a))) (↑(univ : Finset T)) :=
    fun _ _ => mem_univ _
  have h := card_eq_sum_card_fiberwise map
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, ← card_univ, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t _
  let src := Fintype.piFinset (δ := fun _ : Fin a => V) c.descendants
  let dst := Fintype.piFinset (δ := fun _ : Fin a => V) (c.row t)
  have maps : Set.MapsTo c.code (↑(univ.filter (fun perm => c.output perm = t))) (↑(src ×ˢ dst)) := by
    intro perm hperm
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (c.forward perm), ?_⟩
    unfold dst
    rw [← (mem_filter.mp hperm).2]
    exact Fintype.mem_piFinset.mpr (c.belongs perm)
  apply (card_le_card_of_injOn _ maps c.decode.injOn).trans
  unfold src dst
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  apply Nat.mul_le_mul
  · simpa using prod_le_prod' (s := univ) (fun i _ => hm i)
  · simpa using prod_le_prod' (s := univ) (fun i _ => hw t i)

theorem cost [Fintype T] (ha : 0 < a) (hm : ∀ i, (c.descendants i).card ≤ 2^m)
    (hw : ∀ t i, (c.row t i).card ≤ w) (len : w * 2^(4*m) ≤ 2*N) :
    (a:ℝ) * (3*m - logb 2 (2 * exp 1 * N / a)) ≤ logb 2 (Fintype.card T) := by
  have ht : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨c.output 1⟩
  have i : Fin a := ⟨0,ha⟩
  have wp : 0 < w := (card_pos.mpr ⟨_,c.belongs 1 i⟩).trans_le (hw _ _)
  have np : 0 < N := by
    have h : 0 < w * 2^(4*m) := by positivity
    omega
  have cnt := logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (Nat.factorial_pos a)) (Nat.cast_le (α := ℝ) |>.mpr (c.card hm hw))
  have len' := logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (by positivity : 0 < w * 2^(4*m))) (Nat.cast_le (α := ℝ) |>.mpr len)
  have l2 : logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have le : logb 2 (exp 1) = 1 / log 2 := by rw [logb, log_exp]
  push_cast at cnt len'
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_pow, l2] at cnt
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_mul (by positivity)
    (by positivity), l2] at len'
  push_cast at len'
  rw [logb_div (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),l2,le]
  linarith [mul_le_mul_of_nonneg_left len' (Nat.cast_nonneg (α := ℝ) a),factorial_log a]
end Transfer

/-- Turn the predecessor case of Lemma 4 into the input used by the stopping rule. -/
theorem Grid.weak_of_tail {X : Type*} [DecidableEq X] (g : Grid X)
    {n L : ℝ} (hn : 0 < n) (q : X → ℝ)
    (bins : ∀ x ∈ g.T, (g.bin x:ℝ) ≤ q x)
    (tail : ∀ m : ℕ, 24 ≤ m →
      ((g.T.filter fun x => (m:ℝ) ≤ q x).card : ℝ) ≤
        32*L/m + 2*n*(2:ℝ)^(-((m:ℝ)/2))) : g.Weak n L := by
  intro m hm
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have sub : (g.T.filter fun x => m ≤ g.bin x) ⊆ g.T.filter fun x => (m:ℝ) ≤ q x := by
    intro x hx
    obtain ⟨ht,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht,(Nat.cast_le.mpr he).trans (bins x ht)⟩
  have bound := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)).trans (tail m hm)
  apply (mul_le_mul_of_nonneg_right bound mp.le).trans
  rw [add_mul,div_mul_cancel₀ _ mp.ne', rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_neg, exp_neg]
  have he := add_one_le_exp (log 2 * (m/2))
  have low : (m:ℝ) / 4 ≤ exp (log 2 * (m/2)) := by
    linarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le mp.le]
  have hb : (exp (log 2 * (m/2)))⁻¹ * m ≤ 4 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hb hn.le]
end
end Dag.Scale
