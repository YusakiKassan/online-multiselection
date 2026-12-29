import Dag.Clock
import Dag.Budgets

/-! Proposition 7, (12). Pair the original heights 2r+1 and 2r+2.
The four colors distinguish spine and off-spine at each height. -/
namespace Dag.Clock
open Finset Real
noncomputable section

def logPlus (δ b : ℕ) := max 0 (logb 2 ((δ:ℝ)/b))

theorem merge_position {V : Type*} (through : Finset V) (rank : V → ℕ)
    (distinct : Set.InjOn rank ↑through) {s u i b : ℕ} (before : ∀ v ∈ through,
      s ≤ rank v ∧ rank v < u) (hit : i < s + b) :
    through.card ≤ u-i + b := by
  have sub : Set.MapsTo rank ↑through ↑(Ico s u) := fun _ h => mem_Ico.mpr (before _ h)
  have := card_le_card_of_injOn rank sub distinct
  rw [Nat.card_Ico] at this
  omega

theorem far_level {r k b δ : ℕ} (hb : 0 < b) (pos : k ≤ δ+b) (far : b*2^r < k) :
    (r:ℝ) ≤ 1 + logPlus δ b := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hb
  have bound : (2:ℝ)^r ≤ 2*max 1 ((δ:ℝ)/b) := by
    have h : (b:ℝ)*2^r ≤ (δ:ℝ)+b := by exact_mod_cast (far.le.trans pos)
    have lo := le_max_right (1:ℝ) ((δ:ℝ)/b)
    have hi := le_max_left (1:ℝ) ((δ:ℝ)/b)
    apply le_of_mul_le_mul_right _ hp
    linarith [(div_le_iff₀ hp).mp lo,mul_le_mul_of_nonneg_right hi hp.le]
  have mx : 0 < max 1 ((δ:ℝ)/b) := lt_max_of_lt_left zero_lt_one
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) bound
  rw [logb_pow,logb_mul (by norm_num) mx.ne',
    show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold logPlus
  rcases le_total ((δ:ℝ)/b) 1 with e | e
  · rw [max_eq_left e,logb_one];exact le_max_left _ _
  · rw [max_eq_right e];exact le_max_right _ _

variable {X Y : Type*} [DecidableEq Y]

/-- A complete earlier subtree pays for an off-spine visit, and the
first subtree one height lower pays for a spine visit. Positions are
zero based in the single merged order across all lists. -/
structure Paths (hits : Finset X) (k : X → ℕ) where
  visit : ℕ → X → Finset Y
  small : ∀ r i, i ∈ hits → (visit r i).card ≤ 4
  tickets : ℕ → Y → Finset (ℕ × Fin 4)
  enough : ∀ r i, i ∈ hits → ∀ v ∈ visit r i, 2^(2*r) ≤ (tickets r v).card
  earlier : ∀ r i, i ∈ hits → ∀ v ∈ visit r i, ∀ p ∈ tickets r v, p.1 < k i
  separate : ∀ r v w, v ≠ w → Disjoint (tickets r v) (tickets r w)

namespace Paths
variable {hits : Finset X} {k : X → ℕ} (p : Paths (Y := Y) hits k)

def early (b r : ℕ) := (hits.filter (fun i => k i ≤ b*2^r)).biUnion (p.visit r)
def later (b r : ℕ) (i : X) := if b*2^r < k i then (p.visit r i).card else 0

theorem early_count (b r : ℕ) :
    ((p.early b r).card : ℝ) ≤ 4*b / (2:ℝ)^r := by
  let S := p.early b r
  have sub : S.biUnion (p.tickets r) ⊆ range (b*2^r) ×ˢ (univ : Finset (Fin 4)) := by
    intro a ha
    obtain ⟨v,hv,ha⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hv
    obtain ⟨ih,le⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_range.mpr ((p.earlier r i ih v he _ ha).trans_le le), mem_univ _⟩
  have bound := card_le_card sub
  rw [card_biUnion (fun v _ w _ ne => p.separate r v w ne),card_product,card_range,card_univ,
    Fintype.card_fin] at bound
  have low : S.card * 2^(2*r) ≤ b*2^r*4 := by
    apply le_trans _ bound
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact p.enough _ _ (mem_filter.mp hi).1 _ hv
  rw [two_mul,pow_add,← mul_assoc,mul_right_comm b] at low
  rw [le_div_iff₀ (by positivity),mul_comm 4]
  exact_mod_cast Nat.le_of_mul_le_mul_right low (by positivity)

omit [DecidableEq Y] in
theorem later_count {b : ℕ} (hb : 0 < b) (H : ℕ) (i : X) (hi : i ∈ hits)
    {δ : ℕ} (hk : k i ≤ δ+b) :
    (∑ r ∈ range H, (p.later b r i : ℝ)) ≤ 4*(2+logPlus δ b) := by
  let S := (range H).filter fun r => b*2^r < k i
  have ht : (S.card:ℝ) ≤ 2 + logPlus δ b := by
    rcases S.eq_empty_or_nonempty with e | h
    · rw [e,card_empty,Nat.cast_zero]; unfold logPlus; positivity
    have sz := card_le_card (show S ⊆ range (S.max' h + 1) from
      fun _ hr => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hr)))
    rw [card_range] at sz
    have f := far_level hb hk (mem_filter.mp (max'_mem S h)).2
    have sz' := Nat.cast_le (α := ℝ) |>.mpr sz
    push_cast at sz'
    linarith
  simp only [later,Nat.cast_ite,Nat.cast_zero,← sum_filter]
  apply le_trans (b := ∑ _r ∈ S, (4:ℝ))
  · exact sum_le_sum fun r _ => by exact_mod_cast p.small r i hi
  rw [sum_const,nsmul_eq_mul]
  linarith

theorem closed {b : ℕ} (hb : 0 < b) (H : ℕ) (δ : X → ℕ)
    (num : hits.card ≤ b) (position : ∀ i ∈ hits, k i ≤ δ i + b) :
    (((range H).biUnion fun r => hits.biUnion (p.visit r)).card : ℝ) + hits.card ≤
      17*b + 4*∑ i ∈ hits, logPlus (δ i) b := by
  let a := fun r => ((p.early b r).card : ℝ)
  let u := fun r : ℕ => 8*(b:ℝ)/2^r
  have near : ∑ r ∈ range H, a r ≤ 8*b := by
    have bd := Compression.telescope a u (fun _ => 0) H (by
      intro r _
      have e : u (r+1) = 4*b/2^r := by unfold u;rw [pow_succ]; ring
      have e' : u r = 2*(4*b/2^r) := by unfold u;ring
      rw [e,e',add_zero]
      unfold a
      linarith [p.early_count b r]) (by unfold u; positivity)
    simpa [u] using bd
  have far : ∑ r ∈ range H, ∑ i ∈ hits, (p.later b r i : ℝ) ≤
      8*hits.card + 4*∑ i ∈ hits, logPlus (δ i) b := by
    rw [sum_comm]
    have h := sum_le_sum (s := hits) fun i hi => p.later_count hb H i hi (position i hi)
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
    linarith
  have layer (r) : ((hits.biUnion (p.visit r)).card : ℝ) ≤
      a r + ∑ i ∈ hits, (p.later b r i : ℝ) := by
    let U := hits.filter fun i => b*2^r < k i
    have sub : hits.biUnion (p.visit r) ⊆ p.early b r ∪ U.biUnion (p.visit r) := by
      intro v hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      rcases le_or_gt (k i) (b*2^r) with e | e
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,hv⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,hv⟩)
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    simp only [later,a,Nat.cast_ite,Nat.cast_zero,← sum_filter]
    exact_mod_cast h
  have h := sum_le_sum (s := range H) fun r _ => layer r
  rw [sum_add_distrib] at h
  have union := Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := range H)
    (t := fun r => hits.biUnion (p.visit r)))
  rw [Nat.cast_sum] at union
  linarith [Nat.cast_le (α := ℝ) |>.mpr num]
end Paths
end
end Dag.Clock
