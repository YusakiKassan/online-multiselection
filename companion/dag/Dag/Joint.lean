import Dag.Counting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3. A direct joint estimate with an explicit within-batch correction. -/
namespace Dag
open Finset Real
variable {V : Type*} [DecidableEq V] {xs : List V} {bs : List ℕ}

/-- A lower bound on each label's factor, expressed on the actual batches. -/
theorem ambiguity_le {c : V → ℕ} (hn : xs.Nodup) (hl : bs.sum = xs.length)
    (hc : ∀ t ∈ cut bs xs, ∀ x ∈ t, t.card ≤ c x) :
    ambiguity bs ≤ ∏ x ∈ xs.toFinset, c x := by
  induction bs generalizing xs with
  | nil =>
    have e : xs = [] := List.length_eq_zero_iff.mp hl.symm
    simp [e, ambiguity]
  | cons b bs ih =>
    rw [List.sum_cons] at hl
    have nt : (xs.take b).Nodup := List.Pairwise.take hn
    have ht : (xs.take b).toFinset.card = b := by
      rw [List.toFinset_card_of_nodup nt, List.length_take, min_eq_left (by omega)]
    have part : (xs.take b).toFinset ∪ (xs.drop b).toFinset = xs.toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    have dis : Disjoint (xs.take b).toFinset (xs.drop b).toFinset := by
      have ha : (xs.take b ++ xs.drop b).Nodup := by rwa [List.take_append_drop]
      rw [disjoint_left]
      exact fun x hx hy => (List.nodup_append.mp ha).2.2 x (List.mem_toFinset.mp hx)
        x (List.mem_toFinset.mp hy) rfl
    rw [← part, prod_union dis]
    apply Nat.mul_le_mul (Nat.factorial_le_pow b |>.trans _)
    · exact ih (List.Pairwise.drop hn) (by rw [List.length_drop]; omega)
        (fun t h => hc t (List.mem_cons_of_mem _ h))
    · calc
        b ^ b = ∏ _x ∈ (xs.take b).toFinset, b := by rw [prod_const, ht]
        _ ≤ _ := prod_le_prod' fun x hx => ht ▸ hc _ (by simp [cut]) x hx

noncomputable def charge (d b k : ℕ) : ℝ :=
  max 0 (logb 2 ((d : ℝ) / ↑(b * (1 + k))))

private theorem charge_eq {d b k : ℕ} (hd : 0 < d) (hb : 0 < b) :
    charge d b k = logb 2 d - logb 2 ↑(min d (b * (1 + k))) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have he : 0 < ((b * (1 + k) : ℕ) : ℝ) := by positivity
  unfold charge
  rw [logb_div hd'.ne' he.ne']
  rcases le_total d (b * (1 + k)) with h | h
  · have hl := logb_le_logb_of_le (b := 2) (by norm_num) hd' (Nat.cast_le.mpr h)
    rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr hl)]
  · have hl := logb_le_logb_of_le (b := 2) (by norm_num) he (Nat.cast_le.mpr h)
    rw [min_eq_right h, max_eq_right (sub_nonneg.mpr hl)]

variable [Fintype V] {E : Graph V} {d b k : V → ℕ}

noncomputable def L (E : Graph V) (bs : List ℕ) := logb 2 (M E bs)

theorem L_nonneg (h : Acyclic E) (bs : List ℕ) : 0 ≤ L E bs :=
  logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ M E bs from M_pos h bs))

/-- If the remaining factorial loss is at most 2^r, all charges together
cost at most L + 2n + r. No restriction on the successor counts is needed. -/
theorem joint_with_loss (h : Extension E xs) (w : Windows E xs d)
    (hc : Composition (Fintype.card V) bs) (A : Finset V) (hb : ∀ x, 0 < b x)
    {r : ℕ} (loss : ambiguity bs ≤ (∏ x, min (d x) (b x * (1 + k x))) * 2 ^ r) :
    ∑ x ∈ A, charge (d x) (b x) (k x) ≤ L E bs + 2 * Fintype.card V + r := by
  let c := fun x => min (d x) (b x * (1 + k x))
  have dp (x) : 0 < d x := w.pos x
  have cp (x) : 0 < c x := lt_min (dp x) (Nat.mul_pos (hb x) (by omega))
  have mp : 0 < M E bs := M_pos ((acyclic_iff_extension _).mpr ⟨_, h⟩) bs
  have cnt : ∏ x, d x ≤ M E bs * ((∏ x, c x) * 2 ^ r) * 4 ^ Fintype.card V :=
    (window_table_count h w hc).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ loss))
  have cnt' : ∏ x, (d x : ℝ) ≤
      (M E bs : ℝ) * ((∏ x, (c x : ℝ)) * 2 ^ r) * 4 ^ Fintype.card V := by
    exact_mod_cast cnt
  have dp' : 0 < ∏ x, (d x : ℝ) := prod_pos fun x _ => by exact_mod_cast dp x
  have cp' : 0 < ∏ x, (c x : ℝ) := prod_pos fun x _ => by exact_mod_cast cp x
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) dp' cnt'
  have l2 : logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have l4 : logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, l2]; norm_num
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_mul cp'.ne' (by positivity), logb_pow, logb_pow, l2, l4,
      logb_prod _ _ (fun x _ => (Nat.cast_pos.mpr (dp x)).ne'),
      logb_prod _ _ (fun x _ => (Nat.cast_pos.mpr (cp x)).ne')] at hlog
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := fun x => charge (d x) (b x) (k x)) (subset_univ A)
    (fun _ _ _ => le_max_left _ _))
  simp only [show ∀ x, charge (d x) (b x) (k x) = logb 2 (d x) - logb 2 (c x) from fun x => charge_eq (dp x) (hb x)]
  rw [sum_sub_distrib]
  unfold L
  change (∑ x, logb 2 (d x)) - (∑ x, logb 2 (c x)) ≤ _
  linarith

/-- An unbounded-batch case. Every label has a backwards window at least
as long as its reference batch. -/
theorem joint_long_windows (h : Extension E xs) (w : Windows E xs d)
    (hc : Composition (Fintype.card V) bs) (A : Finset V) (hb : ∀ x, 0 < b x)
    (width : ∀ t ∈ cut bs xs, ∀ x ∈ t, t.card = b x)
    (hd : ∀ x, b x ≤ d x) (k : V → ℕ) :
    ∑ x ∈ A, charge (d x) (b x) (k x) ≤ L E bs + 2 * Fintype.card V := by
  have hl : ambiguity bs ≤ (∏ x, min (d x) (b x * (1 + k x))) * 2 ^ 0 := by
    rw [pow_zero, mul_one, ← show xs.toFinset = univ by ext; simp [h.mem]]
    apply ambiguity_le h.nodup (hc.2.trans h.length.symm)
    intro t ht x hx
    rw [width t ht x hx]
    exact le_min (hd x) (Nat.le_mul_of_pos_right _ (by omega))
  simpa using joint_with_loss h w hc A hb hl

/-- A bounded-batch case. The radii may be arbitrary on the marked set,
and can always be extended by one on its complement. -/
theorem joint_small_batches (h : Extension E xs) (w : Windows E xs d)
    (hc : Composition (Fintype.card V) bs) (A : Finset V) (hb : ∀ x, 0 < b x)
    (small : ∀ a ∈ bs, a ≤ 2 ^ 35) (k : V → ℕ) :
    ∑ x ∈ A, charge (d x) (b x) (k x) ≤ L E bs + 37 * Fintype.card V := by
  have aux : ∀ as : List ℕ, (∀ a ∈ as, a ≤ 2 ^ 35) →
      ambiguity as ≤ 2 ^ (35 * as.sum) := by
    intro as ha
    induction as with
    | nil => simp [ambiguity]
    | cons a as ih =>
      rw [List.sum_cons, Nat.mul_add, pow_add, pow_mul]
      exact Nat.mul_le_mul ((Nat.factorial_le_pow a).trans
        (Nat.pow_le_pow_left (ha a (by simp)) _))
        (ih fun i hi => ha i (List.mem_cons_of_mem _ hi))
  have ha := aux bs small
  rw [hc.2] at ha
  have hp : 0 < ∏ x, min (d x) (b x * (1 + k x)) :=
    prod_pos fun x _ => lt_min (w.pos x) (Nat.mul_pos (hb x) (by omega))
  have hh := joint_with_loss h w hc A hb (k := k)
    (ha.trans (Nat.le_mul_of_pos_left _ hp))
  push_cast at hh
  linarith
end Dag

namespace Dag
variable {V : Type*} [DecidableEq V] [Fintype V] {E : Graph V} {xs : List V}

/-- In the statement of Theorem 5 the radii are only specified on A. -/
theorem joint_on_marks (h : Extension E xs) {bs : List ℕ}
    (hc : Composition (Fintype.card V) bs) (A : Finset V) (d b k : V → ℕ)
    (hb : ∀ x, 0 < b x) (small : ∀ a ∈ bs, a ≤ 2 ^ 35)
    (pos : ∀ x ∈ A, 1 ≤ d x) (left : ∀ x ∈ A, d x ≤ xs.idxOf x + 1)
    (pred : ∀ y ∈ A, ∀ x, Relation.TransGen E x y → xs.idxOf x + d y ≤ xs.idxOf y) :
    ∑ x ∈ A, charge (d x) (b x) (k x) ≤ L E bs + 37 * Fintype.card V := by
  let D := fun x => if x ∈ A then d x else 1
  have w : Windows E xs D := by
    constructor
    · intro x
      unfold D
      split
      · exact pos x ‹_›
      · exact le_rfl
    · intro x
      unfold D
      split
      · exact left x ‹_›
      · omega
    · intro x y e
      unfold D
      split
      · exact pred y ‹_› x e
      · exact h.path e
  apply le_trans _ (joint_small_batches h w hc A hb small k)
  exact le_of_eq (Finset.sum_congr rfl fun x hx => by simp [D, hx])
end Dag
