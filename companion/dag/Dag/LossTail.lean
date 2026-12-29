import Dag.CoinTail

/-! A dominating variable for losses. Even when a block changes
identity, the missed initial segments of unrelated lists are unchanged. -/
namespace Dag.Compression.Coins
open Finset
open scoped Classical
noncomputable section
variable {pool : Finset ℕ} {B : ℕ} [NeZero B] (N : Neighbours)

def burden (w : Tape pool B) : ℝ := ∑ a ∈ N.active, ((misses N (draw w) a).card : ℝ)
def adj (i) := N.active.filter fun a => i ∈ (range (N.degree a)).image (N.nbr a)

theorem local_burden {J : ℝ} (jp : 1 ≤ J)
    (degree : ∀ a ∈ N.active, ((N.degree a):ℝ) ≤ J)
    (incident : ∀ i ∈ pool, ((adj N i).card:ℝ) ≤ J) :
    Local (burden (pool := pool) (B := B) N) (J^2) := by
  intro i hi x y eq
  unfold burden
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let M (w : Tape pool B) a := ((misses N (draw w) a).card : ℝ)
  calc
    _ ≤ ∑ a ∈ N.active, if a ∈ adj N i then J else 0 := by
      refine sum_le_sum fun a ha => ?_
      have cap (w) : M w a ≤ J := (Nat.cast_le.mpr
        ((card_filter_le _ _).trans (card_range _).le)).trans (degree a ha)
      change |M x a - M y a| ≤ _
      split
      · have pos (w) : 0 ≤ M w a := by unfold M; positivity
        exact abs_le.mpr ⟨by linarith [cap y,pos x],by linarith [cap x,pos y]⟩
      · rename_i ne
        have same : misses N (draw x) a = misses N (draw y) a := by
          apply filter_congr
          intro j hj
          have agree (v) (hv : v ∈ prefixIds N a j) : draw x v = draw y v := by
            apply eq
            rintro rfl
            exact ne (mem_filter.mpr ⟨ha,image_mono _ (range_mono (mem_range.mp hj)) hv⟩)
          exact ⟨fun h v hv => by rw [← agree _ hv];exact h v hv,
            fun h v hv => by rw [agree _ hv];exact h v hv⟩
        simp [M,same]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,sq]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact (Nat.cast_le.mpr (card_le_card fun _ hx => (mem_filter.mp hx).2)).trans (incident i hi)

private theorem geometric {b : ℝ} (hb : 1 ≤ b) (n) :
    ∑ j ∈ range n, (1-1/b)^(j+1) ≤ b-1 := by
  let q := 1-1/b
  have bp : 0 < b := by linarith
  have qp : 0 ≤ q := sub_nonneg.mpr ((div_le_one bp).mpr hb)
  have eq : q*b = b-1 := by unfold q;field_simp
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [sum_range_succ']
    change (∑ j ∈ range n, q^(j+1+1)) + q^1 ≤ _
    simp only [pow_succ _ (_ + 1),← sum_mul,pow_one]
    change ∑ j ∈ range n, q^(j+1) ≤ b-1 at ih
    linarith [mul_le_mul_of_nonneg_right ih qp]

theorem burden_mean (inside : ∀ a ∈ N.active, (range (N.degree a)).image (N.nbr a) ⊆ pool) :
    (law pool B).mean (burden N) ≤ (N.active.card:ℝ)*B := by
  unfold Law.mean burden
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans (b := ∑ a ∈ N.active, ∑ j ∈ range (N.degree a), (1-1/(B:ℝ))^(j+1))
  · apply le_of_eq
    refine sum_congr rfl fun a ha => ?_
    simp only [misses,← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have sub : prefixIds N a j ⊆ pool :=
      (image_mono _ (range_mono (mem_range.mp hj))).trans (inside a ha)
    rw [missing _ sub,prefixIds,card_image_of_injOn,card_range]
    exact (N.unique a ha).mono (by
      intro i hi
      exact mem_range.mpr ((mem_range.mp hi).trans_le (mem_range.mp hj)))
  · rw [← nsmul_eq_mul,← sum_const]
    have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from Nat.pos_of_ne_zero (NeZero.ne B))
    exact sum_le_sum fun a _ => (geometric hb _).trans (sub_le_self _ zero_le_one)
end
end Dag.Compression.Coins
