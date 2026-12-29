import Dag.Intervals
import Dag.Expectation

/-! Assembly of the deterministic entropy accounting and the finite-law corollary. -/
namespace Dag
open Intervals

variable {V Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [DecidableEq Ω]
  {E : Graph V} {xs : List V}

/-- The interval families may depend on both tape and composition.
Uncharged blocks represent the gaps between disjoint buffers. -/
def PartitionOf (xs : List V) := {parts : List (Bool × List V) // labels parts = xs}

omit [DecidableEq Ω] [Fintype Ω] in
theorem two_depth_bound (he : Extension E xs) (bs : List ℕ)
    (first second : PartitionOf xs) :
    budget E bs first.val + budget E bs second.val ≤ 2 * L E bs := by
  have hx : Extension E (labels first.val) := first.property.symm ▸ he
  have hy : Extension E (labels second.val) := second.property.symm ▸ he
  rw [two_mul]
  exact add_le_add (disjoint_budget hx bs) (disjoint_budget hy bs)

/-- Conditional time conclusion of Theorem 1. The numerical envelope
on the common event and the tail and worst-case bounds are explicit inputs. -/
theorem two_depth_expected (he : Extension E xs) (hn : 1 ≤ Fintype.card V)
    (μ : Law Ω) (bad : Finset Ω) (B m : ℕ) (time : Ω → List ℕ → ℝ)
    {C W D : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W) (hd : 0 ≤ D)
    (rare : μ.mass bad * (Fintype.card V : ℝ)^3 ≤ D)
    (levels : ∀ w ∉ bad, ∀ bs, Composition (Fintype.card V) bs →
      ∃ first second : PartitionOf xs,
        time w bs ≤ C * (Fintype.card V + (m : ℝ) +
          L E (Buffer.schedule B 0 (Fintype.card V) bs) +
          budget E bs first.val + budget E bs second.val))
    (worst : ∀ w bs, Composition (Fintype.card V) bs →
      time w bs ≤ W * (m + (Fintype.card V : ℝ) * Real.logb 2 (2 * Fintype.card V)))
    (ask : Ω → Request V) :
    let sizes := fun w => requests (ask w) [] xs
    μ.mean (fun w => time w (sizes w)) ≤
      (6 * C + 2 * W * D) * (Fintype.card V + (m : ℝ) + μ.mean (fun w => L E (sizes w))) := by
  have ha := (acyclic_iff_extension E).mpr ⟨_, he⟩
  rw [show (6 : ℝ) * C = 3 * (2 * C) by ring]
  refine adaptive_time he hn μ bad B m time (by positivity) hw hd rare ?_ worst ask
  intro w h bs hb
  obtain ⟨first, second, bill⟩ := levels w h bs hb
  apply bill.trans
  have h1 := mul_le_mul_of_nonneg_left (two_depth_bound he bs first second) hc
  have h2 := mul_nonneg hc (L_nonneg ha (Buffer.schedule B 0 (Fintype.card V) bs))
  have h3 := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) m)
  have h4 := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  linarith

end Dag
