import Dag.Concentration
import Mathlib.Data.Fintype.BigOperators

/-! Finite independent coordinates. Swapping one coordinate between two
copies preserves their joint weight, which proves centering after exposure. -/
namespace Dag.Independent
open Finset Real
noncomputable section
variable {k : ℕ} {α : Fin k → Type*}
abbrev Tape (α : Fin k → Type*) := (i : Fin k) → α i

def splice (j : ℕ) (x y : Tape α) : Tape α := fun i => if i.val < j then x i else y i
def flipAt (j : ℕ) (x y : Tape α) : Tape α := fun i => if i.val = j then y i else x i

def exchange (j : ℕ) : (Tape α × Tape α) ≃ (Tape α × Tape α) where
  toFun p := (flipAt j p.1 p.2,flipAt j p.2 p.1)
  invFun p := (flipAt j p.1 p.2,flipAt j p.2 p.1)
  left_inv p := by ext i <;> by_cases h : i.val = j <;> simp [flipAt,h]
  right_inv p := by ext i <;> by_cases h : i.val = j <;> simp [flipAt,h]

variable [∀ i, Fintype (α i)] (μ : Law (Tape α)) (f : Tape α → ℝ)

def X (j : ℕ) (x : Tape α) := μ.mean (fun y => f (splice j x y)) - μ.mean f

theorem start (x : Tape α) : X μ f 0 x = 0 := by
  have he : ∀ y, splice 0 x y = y := by intro y; funext i; exact if_neg (Nat.not_lt_zero _)
  simp [X,he]
theorem finish (x : Tape α) : X μ f k x = f x - μ.mean f := by
  have he : ∀ y, splice k x y = x := by intro y; funext i; exact if_pos i.isLt
  simp only [X, he, Law.const]

theorem oscillation (d : ℕ → ℝ)
    (bd : ∀ j < k, ∀ x y : Tape α, (∀ i : Fin k, i.val ≠ j → x i = y i) →
      |f x - f y| ≤ d j)
    (j : ℕ) (hj : j < k) (x : Tape α) :
    |X μ f (j+1) x - X μ f j x| ≤ d j := by
  unfold X
  rw [sub_sub_sub_cancel_right,← Law.sub]
  have h (y) := abs_le.mp (bd j hj (splice (j+1) x y) (splice j x y) (by
    intro i hi
    unfold splice
    split <;> split <;> first | rfl | omega))
  exact abs_le.mpr ⟨(μ.const (-d j)).symm.le.trans (μ.mono (fun y => (h y).1)),
    (μ.mono (fun y => (h y).2)).trans_eq (μ.const _)⟩

theorem centered (p : (i : Fin k) → α i → ℝ)
    (law : ∀ x, μ.weight x = ∏ i, p i (x i)) (j : ℕ) (g : ℝ → ℝ) :
    μ.mean (fun x => g (X μ f j x) * (X μ f (j+1) x - X μ f j x)) = 0 := by
  have past (x y : Tape α) : X μ f j (flipAt j x y) = X μ f j x := by
    have h : ∀ w, splice j (flipAt j x y) w = splice j x w := by
      intro w
      funext i
      by_cases hi : i.val = j <;> simp [splice,flipAt,hi]
    simp only [X,h]
  have mix (x y : Tape α) : splice (j+1) (flipAt j x y) (flipAt j y x) = splice j x y := by
    funext i
    unfold splice flipAt
    split_ifs <;> first | rfl | omega
  have weight (x y : Tape α) : μ.weight (flipAt j x y) * μ.weight (flipAt j y x) =
      μ.weight x * μ.weight y := by
    simp only [law,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i.val = j <;> simp [flipAt,h,mul_comm]
  let term (n : ℕ) (xy : Tape α × Tape α) :=
    μ.weight xy.1 * μ.weight xy.2 * g (X μ f j xy.1) * f (splice n xy.1 xy.2)
  have equality : ∑ xy, term (j+1) xy = ∑ xy, term j xy := by
    rw [← Equiv.sum_comp (exchange j) (term (j+1))]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    change μ.weight (flipAt j x y) * μ.weight (flipAt j y x) * g (X μ f j (flipAt j x y)) *
      f (splice (j+1) (flipAt j x y) (flipAt j y x)) = _
    rw [weight,past,mix]
  have expand (n) : μ.mean (fun x => g (X μ f j x) *
      μ.mean (fun y => f (splice n x y))) = ∑ xy, term n xy := by
    rw [Fintype.sum_prod_type]
    unfold Law.mean
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun y _ => by unfold term; ring
  simp only [show ∀ x, X μ f (j+1) x - X μ f j x =
    μ.mean (fun y => f (splice (j+1) x y)) - μ.mean (fun y => f (splice j x y)) from
      fun x => sub_sub_sub_cancel_right _ _ _, mul_sub]
  rw [Law.sub,expand,expand,equality,sub_self]

theorem bounded_differences (p : (i : Fin k) → α i → ℝ)
    (law : ∀ x, μ.weight x = ∏ i, p i (x i)) (d : ℕ → ℝ)
    (bd : ∀ j < k, ∀ x y : Tape α, (∀ i : Fin k, i.val ≠ j → x i = y i) →
      |f x - f y| ≤ d j) {t D : ℝ} (ht : 0 < t) (hp : 0 < D)
    (hs : ∑ j ∈ range k, d j ^ 2 ≤ D) :
    μ.mass (univ.filter fun w => μ.mean f + t < f w) ≤ exp (-(t^2 / (2*D))) := by
  have h := μ.concentration (X μ f) d k (start μ f) (oscillation μ f d bd)
    (fun j _ => centered μ f p law j) ht hp hs
  simpa only [finish,lt_sub_iff_add_lt',add_comm t] using h
end
end Dag.Independent
