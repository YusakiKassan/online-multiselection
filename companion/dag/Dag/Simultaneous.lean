import Dag.Windows
import Dag.Main

/-! Section 9. A single exceptional set independent of the composition.
The expectation result below does not require coordinate independence. -/
namespace Dag.Windows
open Finset Real Intervals Independent
noncomputable section

variable {V Ω : Type*} [DecidableEq V] [Fintype V] [DecidableEq Ω] [Fintype Ω]
  {E : Graph V} {xs : List V} {C D H W : ℝ} {n K : ℕ}

def Envelope (E : Graph V) (xs : List V) (B m K : ℕ) (C : ℝ)
    (outer : Finset Ω) (bad : Events Ω) (time : Ω → List ℕ → ℝ) : Prop :=
  ∀ w ∉ outer, ∀ bs, Composition (Fintype.card V) bs →
    ∃ first second : PartitionOf xs,
      time w bs ≤ C * (Fintype.card V + (m : ℝ) +
        L E (Buffer.schedule B 0 (Fintype.card V) bs) +
        budget E bs first.val + budget E bs second.val + Z (Fintype.card V) K bad w)

theorem adaptive_with_Z (he : Extension E xs) (hn : 1 ≤ Fintype.card V)
    (μ : Law Ω) (outer : Finset Ω) (bad : Events Ω) (B m : ℕ)
    (time : Ω → List ℕ → ℝ) (hc : 0 ≤ C) (hw : 0 ≤ W) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (exceptional : μ.mass outer * (Fintype.card V : ℝ)^3 ≤ H)
    (rare : ∀ i < K, ∀ j < Fintype.card V, μ.mass (bad i j) * ((i:ℝ)+1)^8 ≤ D)
    (levels : Envelope E xs B m K C outer bad time)
    (worst : ∀ w bs, Composition (Fintype.card V) bs →
      time w bs ≤ W * (m + (Fintype.card V : ℝ) * logb 2 (2 * Fintype.card V)))
    (ask : Ω → Request V) :
    let sizes := fun w => requests (ask w) [] xs
    μ.mean (fun w => time w (sizes w)) ≤
      (6*C + 2*W*H + 4*C*D) * (Fintype.card V + (m : ℝ) +
        μ.mean (fun w => L E (sizes w))) := by
  let net := fun w bs => time w bs - C * Z (Fintype.card V) K bad w
  have h := two_depth_expected he hn μ outer B m net hc hw hh exceptional (by
    intro w ho bs hb
    obtain ⟨p,q,bill⟩ := levels w ho bs hb
    refine ⟨p,q,?_⟩
    unfold net
    linarith) (by
    intro w bs hb
    exact (sub_le_self _ (mul_nonneg hc (nonneg _ _ _ _))).trans (worst w bs hb)) ask
  dsimp only [net] at h
  rw [Law.sub,Law.scale] at h
  have ha := (acyclic_iff_extension E).mpr ⟨_,he⟩
  have hf := μ.mean_nonneg (fun w => L_nonneg ha (requests (ask w) [] xs))
  have hz := mul_le_mul_of_nonneg_left (linear_mean μ hd rare) hc
  have h0 := mul_nonneg (mul_nonneg hc hd) (add_nonneg (Nat.cast_nonneg (α := ℝ) m) hf)
  dsimp only
  linarith

theorem exponential_cutoff {R : ℝ} (hn : 0 < (n : ℝ)) (hr : 0 < R)
    (scale : 6*R*log n ≤ (n:ℝ)^2) :
    exp (-((n:ℝ)^2 / (2*R))) * (n:ℝ)^3 ≤ 1 := by
  have lo : log ((n:ℝ)^3) ≤ (n:ℝ)^2 / (2*R) := by
    rw [le_div_iff₀ (by positivity), log_pow]
    norm_num
    linarith
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact (log_le_iff_le_exp (by positivity)).mp lo

theorem union_bound (μ : Law Ω) (a b : Finset Ω) :
    μ.mass (a ∪ b) ≤ μ.mass a + μ.mass b := by
  unfold Law.mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => μ.nonneg _)

variable {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)] [DecidableEq (Tape α)]

theorem simultaneous (he : Extension E xs) (hn : 1 ≤ Fintype.card V)
    (μ : Law (Tape α)) (outer : Finset (Tape α)) (bad : Events (Tape α))
    (B m : ℕ) (time : Tape α → List ℕ → ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (exceptional : μ.mass outer * (Fintype.card V : ℝ)^3 ≤ H)
    (rare : ∀ i < K, ∀ j < Fintype.card V, μ.mass (bad i j) * ((i:ℝ)+1)^8 ≤ D)
    (levels : Envelope E xs B m K C outer bad time)
    (p : (i : Fin k) → α i → ℝ) (law : ∀ x, μ.weight x = ∏ i, p i (x i))
    (affected : ℕ → ℕ → Finset ℕ)
    (stable : ∀ l < k, ∀ x y : Tape α, (∀ i : Fin k, i.val ≠ l → x i = y i) →
      ∀ i < K, ∀ j < Fintype.card V, j ∉ affected l i → (x ∈ bad i j ↔ y ∈ bad i j))
    {R : ℝ} (hr : 0 < R) (hs : ∑ l ∈ range k, (changeBound K affected l)^2 ≤ R)
    (scale : 6*R*log (Fintype.card V) ≤ (Fintype.card V : ℝ)^2) :
    ∃ exceptionalSet : Finset (Tape α),
      μ.mass exceptionalSet * (Fintype.card V : ℝ)^3 ≤ H + 1 ∧
      ∀ w ∉ exceptionalSet, ∀ bs, Composition (Fintype.card V) bs →
        time w bs ≤ C*((3+4*D)*Fintype.card V + (m:ℝ) + 3*L E bs) := by
  let z := Z (Fintype.card V) K bad
  let spike := univ.filter fun w => μ.mean z + Fintype.card V < z w
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have tail := bounded_differences μ z p law (changeBound K affected)
    (fun l hl x y h => changes affected l x y (stable l hl x y h)) hp hr hs
  have hz : μ.mass spike * (Fintype.card V : ℝ)^3 ≤ 1 :=
    (mul_le_mul_of_nonneg_right tail (by positivity)).trans (exponential_cutoff hp hr scale)
  refine ⟨outer ∪ spike, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (union_bound μ outer spike)
      (show 0 ≤ (Fintype.card V : ℝ)^3 by positivity)
    linarith
  intro w good bs hb
  rw [mem_union,not_or] at good
  obtain ⟨first,second,charge⟩ := levels w good.1 bs hb
  have zgood : z w ≤ μ.mean z + Fintype.card V :=
    le_of_not_gt fun h => good.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold z at zgood
  have h1 := Buffer.split_log ((acyclic_iff_extension E).mpr ⟨_,he⟩) B hb
  have h2 := two_depth_bound he bs first second
  exact charge.trans (mul_le_mul_of_nonneg_left (by linarith [linear_mean μ hd rare]) hc)
end
end Dag.Windows
