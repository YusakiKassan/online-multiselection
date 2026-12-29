import Dag.Compressed
import Dag.Simultaneous

/-! Concentration for a fresh draw on the finite active pool. -/
namespace Dag.Compression.Coins
open Finset Real
open scoped Classical
noncomputable section
variable {pool : Finset ℕ} {B : ℕ} [NeZero B]

abbrev ArrayOf (pool : Finset ℕ) (B : ℕ) := Fin pool.card → Fin B
def toTape (pool : Finset ℕ) (B : ℕ) : ArrayOf pool B ≃ Tape pool B :=
  Equiv.arrowCongr pool.equivFin.symm (Equiv.refl _)

def pulled (pool : Finset ℕ) (B : ℕ) [NeZero B] : Law (ArrayOf pool B) where
  weight x := (law pool B).weight (toTape pool B x)
  nonneg _ := (law pool B).nonneg _
  total := ((toTape pool B).sum_comp (law pool B).weight).trans (law pool B).total

def Local (f : Tape pool B → ℝ) (d : ℝ) : Prop :=
  ∀ a ∈ pool, ∀ x y : Tape pool B, (∀ i, i ≠ a → draw x i = draw y i) → |f x - f y| ≤ d

theorem tail (f : Tape pool B → ℝ) {N J u : ℝ} (hn : 0 < N) (hj : 1 ≤ J)
    (hu : 0 < u) (sz : (pool.card:ℝ) ≤ 2*N) (bound : Local f (J^2)) :
    (law pool B).mass (univ.filter fun w => (law pool B).mean f + u < f w) ≤
      exp (-(u^2/(4*N*J^4))) := by
  let e := toTape pool B
  let μ := pulled pool B
  have factor (x : ArrayOf pool B) : μ.weight x = ∏ _i : Fin pool.card, (1/(B:ℝ)) := by
    change 1 / (Fintype.card (Tape pool B) : ℝ) = _
    unfold Tape
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,prod_const,card_univ,
      Fintype.card_fin,Nat.cast_pow,div_pow,one_pow]
  have diff (j) (lt : j < pool.card) (x y : ArrayOf pool B)
      (eq : ∀ i : Fin pool.card, i.val ≠ j → x i = y i) :
      |f (e x) - f (e y)| ≤ J^2 := by
    let a := pool.equivFin.symm ⟨j,lt⟩
    apply bound a.val a.property
    intro i ne
    by_cases hi : i ∈ pool
    · have n : (pool.equivFin ⟨i,hi⟩).val ≠ j := by
        intro he
        have h : (⟨i,hi⟩ : ↥pool) = a := pool.equivFin.injective
          ((Fin.ext he).trans (pool.equivFin.apply_symm_apply ⟨j,lt⟩).symm)
        exact ne (congrArg Subtype.val h)
      simp only [draw,dif_pos hi]
      change decide (x (pool.equivFin ⟨i,hi⟩) = 0) = decide (y (pool.equivFin ⟨i,hi⟩) = 0)
      rw [eq _ n]
    · simp [draw,hi]
  have jp : 0 < J := by linarith
  have d : ∑ _ ∈ range pool.card, (J^2)^2 ≤ 2*N*J^4 := by
    rw [sum_const,card_range,nsmul_eq_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_right sz (by positivity)
  have h := Independent.bounded_differences (α := fun _ : Fin pool.card => Fin B) μ (fun x => f (e x))
    (fun _ _ => 1/(B:ℝ)) factor (fun _ => J^2) diff hu (by positivity) d
  have mean : μ.mean (fun x => f (e x)) = (law pool B).mean f :=
    e.sum_comp (fun w => (law pool B).weight w * f w)
  rw [mean,show 2*(2*N*J^4) = 4*N*J^4 by ring] at h
  unfold Law.mass at *
  rw [sum_filter,← e.sum_comp (fun w => if (law pool B).mean f + u < f w
    then (law pool B).weight w else 0)]
  rw [sum_filter] at h
  exact h

def scan (w : Tape pool B) (f : ℕ → ℝ) := ∑ i ∈ pool, if draw w i then f i else 0

theorem local_scan (f : ℕ → ℝ) {J} (low : ∀ i ∈ pool, 0 ≤ f i)
    (high : ∀ i ∈ pool, f i ≤ J) : Local (fun w : Tape pool B => scan w f) J := by
  intro a ha x y eq
  simp only [scan,← sum_sub_distrib]
  rw [sum_eq_single_of_mem a ha (by intro i _ n;rw [eq _ n,sub_self])]
  have h := high a ha
  have l := low a ha
  split_ifs <;> simp [abs_of_nonneg l,h] <;> linarith
end
end Dag.Compression.Coins
