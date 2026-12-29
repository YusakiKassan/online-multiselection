import Dag.Segments

/-! A predecessor tail sufficient for the density theorem.
Charge short blocks to local table counts and long ones to their length. -/
namespace Dag.Scale.Weak
open Finset Real Grid Slices Intervals Decoding
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {ref : List V}
  {E : Graph V} {bs : List ℕ} {d K : ℕ → ℕ} {A : Finset ℕ} {m : ℕ}

theorem predecessor (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (rad : Radii E ref A d K) (hm : 24 ≤ m)
    (s : Finset ℕ) (sub : s ⊆ A) (large : ∀ i ∈ s, 2^m * width bs i ≤ d i)
    (cap : ℕ) (bound : cap ≤ ref.length) (inside : ∀ i ∈ s, i < cap) :
    (s.card:ℝ)*m ≤ 32 * logb 2 (localTables E bs (ref.take cap)).card + 8*cap := by
  let D := 2^(m/2)
  have dp : 0 < D := by unfold D;positivity
  have power : D*D ≤ 2^m := by
    unfold D
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dl : m ≤ 4*D := by
    have f : m/2 < D := Nat.lt_two_pow_self
    omega
  have pos (c) : 0 ≤ logb 2 (localTables E bs (ref.take c)).card :=
    logb_nonneg (by norm_num) (by
      exact_mod_cast (show 1 ≤ _ from local_pos (E := E) (List.Pairwise.take (global_ordered h)) _))
  induction s using Finset.strongInductionOn generalizing cap with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ne
    · rw [e,card_empty,Nat.cast_zero,zero_mul]
      exact add_nonneg (mul_nonneg (by norm_num) (pos _)) (by positivity)
    have widthPos (i) (hi : i ∈ s) : 0 < width bs i := width_pos _ (by
      rw [hc.2,← h.length]; exact (inside i hi).trans_le bound)
    obtain ⟨k,q,kp,hq,eq,goodSize,stop⟩ := maximum ne dp _ widthPos
    let S := wide s q D (width bs) k
    have witness (i) (hi : i ∈ S) : i ∈ s ∧ q ≤ i ∧ D*k ≤ d i := by
      obtain ⟨hi,high⟩ := mem_filter.mp hi
      obtain ⟨hi,le⟩ := mem_filter.mp hi
      refine ⟨hi,le,?_⟩
      apply (Nat.mul_le_mul_left D high).trans
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ power).trans (large i hi)
    have low : (k+3)/4 ≤ S.card := by change k ≤ 4*S.card at goodSize; omega
    have hp : 0 < (k+3)/4 := by omega
    have long (l) (big : D*k ≤ l) : (2:ℝ)*k*m ≤ 8*l := by
      have a := Nat.mul_le_mul_left (2*k) dl
      exact_mod_cast (show 2*k*m ≤ 8*l by
        apply a.trans
        calc
          _ = 8*(D*k) := by ring
          _ ≤ _ := Nat.mul_le_mul_left 8 big)
    by_cases enough : 2*k ≤ s.card
    case neg =>
      obtain ⟨i,hi⟩ := card_pos.mp (hp.trans_le low)
      obtain ⟨hi,_,hd⟩ := witness i hi
      have b := long cap (hd.trans ((rad.left i (sub hi)).2.1.trans (inside i hi)))
      have c : (s.card:ℝ) ≤ 2*k := by exact_mod_cast (Nat.le_of_not_ge enough)
      linarith [pos cap,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) m)]
    obtain ⟨lo,hl,hlo⟩ := select (show 0 < 2*k by omega) enough
    obtain ⟨lq,targets⟩ := many kp hl hlo eq stop
    have lc := inside lo hl
    let T := narrow s lo q D (width bs) k
    have cost : (2:ℝ)*k*m ≤ 32 * price E bs ref lo (cap-lo) + 8*((cap-lo:ℕ):ℝ) := by
      rcases le_or_gt (D*k) (cap-lo) with big | small
      · have ho : Ordered E (slice ref lo (cap-lo)) := (global_ordered h).drop.take
        have p : 0 ≤ price E bs ref lo (cap-lo) := logb_nonneg (by norm_num)
          (by exact_mod_cast (show 1 ≤ _ from local_pos ho (shift lo bs)))
        linarith [long _ big]
      let w := 2*k / D
      have src (i) (hi : i ∈ S) : q ≤ i ∧ i < cap ∧ ∀ p, PathAt E ref p i → p < lo := by
        obtain ⟨is,qi,di⟩ := witness i hi
        have top := inside i is
        refine ⟨qi,top,fun p path => ?_⟩
        have := (rad.left i (sub is)).2.2 p path
        omega
      have dst (j) (hj : j ∈ T) : lo ≤ j ∧ j < q ∧ width bs j ≤ w := by
        obtain ⟨hj,jq,small'⟩ := mem_filter.mp hj
        exact ⟨(mem_filter.mp hj).2,jq,(Nat.le_div_iff_mul_le dp).mpr
          (by rw [mul_comm]; exact small'.le)⟩
      have wp : 0 < w := by
        obtain ⟨j,hj⟩ := card_pos.mp (hp.trans_le targets)
        exact (widthPos j (mem_filter.mp (mem_filter.mp hj).1).1).trans_le (dst j hj).2.2
      have c := early_price h hc lq.le (inside q hq).le bound src dst hp low targets
      have t := early_cost hm hp wp (by omega : k ≤ 4*((k+3)/4)) (Nat.div_mul_le_self _ _)
      linarith [Nat.cast_nonneg (α := ℝ) (cap-lo)]
    let rest := s \ suffix s lo
    have smaller : rest ⊂ s := ⟨sdiff_subset,fun e =>
      (mem_sdiff.mp (e hl)).2 (mem_filter.mpr ⟨hl,le_rfl⟩)⟩
    have ih' := ih _ smaller (smaller.1.trans sub)
      (fun i hi => large i (smaller.1 hi)) lo (lc.le.trans bound)
      (fun i hi => lt_of_not_ge fun e =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨smaller.1 hi,e⟩))
    have split := prefix_price (global_ordered h) h.nodup bs lo (cap-lo)
    rw [Nat.add_sub_of_le lc.le] at split
    have count : (s.card:ℝ) = rest.card + (2:ℝ)*k := by
      have hsub : suffix s lo ⊆ s := filter_subset _ _
      exact_mod_cast (show s.card = rest.card + 2*k by
        unfold rest
        rw [card_sdiff_of_subset hsub]
        have := card_le_card hsub
        omega)
    rw [Nat.cast_sub lc.le] at cost
    rw [count]
    linarith
end
end Dag.Scale.Weak
