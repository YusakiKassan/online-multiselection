import Dag.Cells

/-! Theorem 5. Density of the original groups across all heights.
The only counting inputs here are a predecessor tail and local transfer. -/
namespace Dag.Scale
open Finset Real
noncomputable section
variable {X : Type*} [DecidableEq X]
namespace Grid
variable (g : Grid X)

structure Prices (L : ℝ) where
  cost : Finset X → ℝ
  nonneg : ∀ I, 0 ≤ cost I
  total : ∀ s ⊆ g.cells, (↑s : Set (Finset X)).PairwiseDisjoint id → ∑ I ∈ s, cost I ≤ L
  transfer : ∀ I ∈ g.cells, ∀ m a : ℕ, 0 < m → 0 < a →
    a ≤ (g.above m I).card → a ≤ (g.below m I).card →
    (a : ℝ) * (3*m - logb 2 (2 * exp 1 * I.card / a)) ≤ cost I

def Weak (n L : ℝ) : Prop :=
  ∀ m : ℕ, 24 ≤ m →
    (((g.T.filter fun x => m ≤ g.bin x).card : ℝ) * m) ≤ 32*L + 8*n

variable {g} {n L Z ε : ℝ} {m : ℕ}
private theorem log_aux {a d : ℝ} (ep : 0 < ε) (eu : ε ≤ 1/8)
    (ha : 0 < a) (hd : 0 < d) (low : ε * d ≤ a)
    (big : 8 ≤ (m:ℝ)*ε^2) :
    logb 2 (2 * exp 1 * d / a) ≤ m := by
  have eq : 2 * exp 1 * d / a ≤ 6 / ε := by
    rw [div_le_div_iff₀ ha ep]
    linarith [mul_le_mul_of_nonneg_right (show 2*exp 1 ≤ 6 by linarith [exp_one_lt_d9])
      (mul_pos hd ep).le]
  apply (logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) eq).trans
  have h := log_ratio (by norm_num : (0:ℝ) < 1) (show 0 < 6/ε by positivity)
  rw [one_mul,logb_one, sub_zero] at h
  have hmul : 0 ≤ 6/ε - 1 := sub_nonneg.mpr ((le_div_iff₀ ep).mpr (by linarith))
  apply h.trans
  apply (mul_le_mul_of_nonneg_left inv_ln hmul).trans
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
  have cancel : 6/ε * ε^2 = 6 * ε := by field_simp
  linarith [sq_nonneg ε]

theorem below_bound (P : Prices g L) (ep : 0 < ε) (eu : ε ≤ 1/8)
    (big : 8 ≤ (m:ℝ)*ε^2) (mp : 0 < m) {I : Finset X} (hi : I ∈ g.stops m ε) :
    ((g.below m I).card : ℝ) ≤ ε * I.card + P.cost I / (2*ε*m) := by
  have p := P.nonneg I
  rcases le_or_gt ((g.below m I).card : ℝ) (ε * I.card) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have sub : g.below m I ⊆ I := fun _ hx => (mem_filter.mp hx).2.1
  have sz := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
  have ip : (0:ℝ) < I.card := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) h) sz
  let a := min (g.above m I).card (g.below m I).card
  obtain ⟨hic,low⟩ := mem_filter.mp (mem_filter.mp hi).1
  have low' : ε * I.card ≤ a := by
    unfold a
    rw [Nat.cast_min]
    exact le_min low h.le
  have ap := (mul_pos ep ip).trans_le low'
  have cost := P.transfer I hic m a mp (Nat.cast_pos.mp ap) (min_le_left _ _) (min_le_right _ _)
  have hl := log_aux ep eu ap ip low' big
  apply sz.trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hl ap.le,
    mul_le_mul_of_nonneg_right low' (Nat.cast_nonneg (α := ℝ) m)]

private theorem thin {x : X} (hx : x ∈ g.T) (ep : 0 < ε) (mp : 0 < m)
    (zp : 0 < Z) (cap : 4 * (m:ℝ) ≤ 33 * Z / ε^2)
    (hd : 2*logb 2 (33*Z) + 5*logb 2 (1/ε) < g.delta x) :
    ((g.group (g.cell x) (g.bin x)).card : ℝ) ≤ ε / ((4*m:ℕ) : ℝ)^2 * (g.cell x).card := by
  let size := ((g.group (g.cell x) (g.bin x)).card : ℝ)
  have sp : 0 < size := Nat.cast_pos.mpr (card_pos.mpr
    ⟨x,mem_filter.mpr ⟨hx,rfl,rfl⟩⟩)
  have jp : 0 < ((g.cell x).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,(g.assigned _ hx).2⟩)
  have val : logb 2 (((4*m:ℕ):ℝ)^2 / ε) ≤ 2*logb 2 (33*Z) + 5*logb 2 (1/ε) := by
    have c : ((4*m:ℕ):ℝ) ≤ 33 * Z / ε^2 := by push_cast; exact cap
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) c
    rw [logb_div (by positivity) (by positivity), logb_pow] at h
    rw [logb_div (by positivity) ep.ne', logb_pow, logb_div one_ne_zero ep.ne', logb_one]
    push_cast at *
    linarith
  have h := (logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < ((4*m:ℕ):ℝ)^2 / ε) (div_pos jp sp)).mp (val.trans hd.le)
  rw [div_le_div_iff₀ ep sp] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  change size * _ ≤ _
  linarith

theorem stop_bound (P : Prices g L) (ep : 0 < ε) (eu : ε ≤ 1/8) (zp : 0 < Z)
    (big : 8 ≤ (m:ℝ)*ε^2) (mp : 0 < m) (cap : 4 * (m:ℝ) ≤ 33 * Z / ε^2)
    {I : Finset X} (hi : I ∈ g.stops m ε)
    (s : Finset X) (hs : ∀ x ∈ s, x ∈ g.live m ∧ x ∈ I ∧
      2*logb 2 (33*Z) + 5*logb 2 (1/ε) < g.delta x) :
    (s.card : ℝ) ≤ 4*ε*I.card + P.cost I / (2*ε*m) := by
  let A := (g.live m).filter fun x => x ∈ I ∧ I ⊂ g.cell x
  let B := g.below m I
  let R := s \ (A ∪ B)
  have hI := (mem_filter.mp (mem_filter.mp hi).1).1
  have hr : (R.card : ℝ) ≤ ε * I.card := by
    have h := g.sparse R I (4*m) (ε / ((4*m:ℕ):ℝ)^2) (by positivity)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h
    apply h
    intro x hx
    obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
    obtain ⟨hl,hxi,hd⟩ := hs x hx'
    obtain ⟨ht,hbin⟩ := mem_filter.mp hl
    obtain ⟨hj,hxj⟩ := g.assigned x ht
    have meet : ¬ Disjoint I (g.cell x) := fun h => disjoint_left.mp h hxi hxj
    have excl : ¬ I ⊂ g.cell x :=
      fun h => hn (mem_union_left B (mem_filter.mpr ⟨hl,hxi,h⟩))
    have less : g.height (g.cell x) ≤ g.height I := by
      by_contra! h
      exact excl (ssubset_of_subset_of_ne (g.nested _ hI _ hj meet h.le)
        (fun e => h.ne (congrArg g.height e)))
    have gt : g.height I < g.height (g.cell x) + 4*m := lt_of_not_ge
      fun h => hn (mem_union_right A (mem_filter.mpr ⟨hl,hxi,h⟩))
    exact ⟨ht,g.nested _ hj _ hI (fun e => meet e.symm) less,less,gt,by omega,
      thin ht ep mp zp cap hd⟩
  have cnt : (s.card : ℝ) ≤ A.card + (B.card : ℝ) + R.card := by
    have sub : s ⊆ (A ∪ B) ∪ R := by
      intro x hx
      by_cases h : x ∈ A ∪ B
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have ha : (A.card : ℝ) ≤ 2*ε*I.card := g.ancestors ep hi
  have hb : (B.card : ℝ) ≤ ε * I.card + P.cost I / (2*ε*m) := below_bound P ep eu big mp hi
  linarith
end Grid
end
end Dag.Scale

namespace Dag.Scale.Grid
open Finset Real
noncomputable section
variable {X : Type*} [DecidableEq X] {g : Grid X} {L n : ℝ}

theorem density (P : Prices g L) (hw : g.Weak n L) (hn : 0 < n)
    (hl : 0 ≤ L) (pad : (g.axis.card : ℝ) ≤ 2*n) :
    Tail g.T g.delta n (1+L/n) := by
  intro ε ep eu
  let Z := 1 + L/n
  have hz : 1 ≤ Z := le_add_of_nonneg_right (by positivity)
  have zp : 0 < Z := by linarith
  let m := ⌈8*Z/ε^2⌉₊
  have lower : 8*Z ≤ (m:ℝ)*ε^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have big : 8 ≤ (m:ℝ)*ε^2 := by linarith
  have epsq : ε^2 ≤ 1/64 := by nlinarith
  have mh : 24 ≤ m := by
    have h : 24 ≤ (m:ℝ) := by linarith [mul_le_mul_of_nonneg_left epsq (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast h
  have mp : 0 < m := by omega
  have cap : 4 * (m:ℝ) ≤ 33 * Z / ε^2 := by
    have h : (m:ℝ) < 8*Z/ε^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := (lt_div_iff₀ (by positivity : 0 < ε^2)).mp (show (m:ℝ)-1 < 8*Z/ε^2 by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith
  let S := g.stops m ε
  let D := g.T.filter fun x => m ≤ g.bin x
  let bad := g.T.filter fun x => 2*logb 2 (33*Z) + 5*logb 2 (1/ε) < g.delta x
  let B := fun I : Finset X => bad.filter fun x => x ∈ g.live m ∧ x ∈ I
  have sub : bad ⊆ D ∪ S.biUnion B := by
    intro x hx
    have ht := (mem_filter.mp hx).1
    by_cases hv : m ≤ g.bin x
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hv⟩)
    have hmem : x ∈ g.live m := mem_filter.mpr ⟨ht,lt_of_not_ge hv⟩
    obtain ⟨I,hi,hxi⟩ := g.cover (by linarith : ε ≤ 1) hmem
    exact mem_union_right _ (mem_biUnion.mpr ⟨I,hi,mem_filter.mpr ⟨hx,hmem,hxi⟩⟩)
  have sumBound : (bad.card : ℝ) ≤ D.card + ∑ I ∈ S, ((B I).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (s := S) (t := B)) _))
  have localSum : ∑ I ∈ S, ((B I).card : ℝ) ≤
      4*ε * (∑ I ∈ S, (I.card : ℝ)) + (∑ I ∈ S, P.cost I) / (2*ε*m) := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro I hi
    apply stop_bound P ep eu zp big mp cap hi
    intro x hx
    obtain ⟨h,hx',hxi⟩ := mem_filter.mp hx
    exact ⟨hx',hxi,(mem_filter.mp h).2⟩
  have hs : S ⊆ g.cells := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have lens := (packing (g.disjoint m ε) (fun I hi => g.inside I (hs hi))).trans pad
  have price := P.total S hs (g.disjoint m ε)
  have scale : 8*(n+L) ≤ n * ((m:ℝ)*ε^2) := by
    have hZ : n * Z = n + L := by unfold Z; field_simp
    linarith [mul_le_mul_of_nonneg_left lower hn.le]
  have discard : (D.card : ℝ) ≤ 4*ε^2*n := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr mp : (0:ℝ) < m)
    have hd : (D.card : ℝ)*m ≤ 32*L + 8*n := hw m mh
    linarith
  have deep : (∑ I ∈ S, P.cost I) / (2*ε*m) ≤ ε*n/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have cost := mul_le_mul_of_nonneg_left (show (∑ I ∈ S, (I.card : ℝ)) ≤ 2*n from lens)
    (by positivity : 0 ≤ 4*ε)
  change (bad.card : ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_right eu (show 0 ≤ ε*n by positivity),mul_pos ep hn]

theorem joint (P : Prices g L) (hw : g.Weak n L) (hn : 0 < n)
    (hl : 0 ≤ L) (pad : (g.axis.card : ℝ) ≤ 2*n) (ht : (g.T.card : ℝ) ≤ n)
    {S : ℝ} (count : S ≤ L + (∑ i ∈ g.T, g.delta i) + (2 + 1/log 2) * n) :
    S ≤ L + 2*n*logb 2 (1+L/n) + 37*n ∧ S ≤ 4*L + 37*n :=
  assemble hn hl ht count (density P hw hn hl pad)
end
end Dag.Scale.Grid
