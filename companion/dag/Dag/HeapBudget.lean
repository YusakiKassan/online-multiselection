import Dag.ClockTotal

/-! Appendix B. Finite bounds, including incomplete last ranks. -/
namespace Dag.Heap
open Finset

def target (r : ℕ) := 2^((r-7)/2)
def capacity : ℕ → ℕ
  | 0 => 1
  | r+1 => capacity r + (target (r+1)-1)

theorem small {r} (h : r ≤ 7) : capacity r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [capacity,ih (by omega),target,Nat.sub_eq_zero_of_le h]
    rfl

theorem even (j : ℕ) : target (8+2*j) = 2^j := by
  rw [target,show (8+2*j-7)/2 = j by omega]
theorem odd (j : ℕ) : target (8+2*j+1) = 2^(j+1) := by
  rw [target,show (8+2*j+1-7)/2 = j+1 by omega]

theorem pair_capacity (j : ℕ) : capacity (8+2*j) ≤ 4*2^j ∧
    capacity (8+2*j+1) ≤ 6*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : capacity (8+2*(j+1)) =
        capacity (8+2*j+1) + (target (8+2*(j+1))-1) := by
      rw [show 8+2*(j+1) = 8+2*j+1+1 by omega,capacity]
    rw [even,pow_succ] at e
    constructor
    · rw [pow_succ];omega
    rw [capacity,odd,pow_succ,pow_succ]
    omega

theorem cap (r) : capacity r ≤ 4*target r := by
  by_cases h : r ≤ 7
  · rw [small h,target,Nat.sub_eq_zero_of_le h];decide
  let j := (r-8)/2
  have z := pair_capacity j
  rcases show r = 8+2*j ∨ r = 8+2*j+1 by unfold j;omega with e | e
  · rw [e,even];omega
  · rw [e,odd,pow_succ];omega

/-- An actual bag formed by repeatedly splicing a whole child bag.
The last splice may overshoot the target. -/
inductive Bag : ℕ → ℕ → Prop
  | leaf : Bag 0 1
  | empty (r) : Bag r 0
  | splice {r a b} : Bag (r+1) a → a < target (r+1) → Bag r b → Bag (r+1) (a+b)

theorem Bag.bound {r d} (h : Bag r d) : d ≤ capacity r := by
  induction h with
  | leaf => exact le_rfl
  | empty => exact Nat.zero_le _
  | splice _ lt _ _ ih => rw [capacity];omega

variable {I : ℕ} {f : ℕ → ℕ}

theorem scaled_pair (h : ∀ r, f r * 2^r ≤ I*(4*target r)) (j) :
    (f (8+2*j) + f (8+2*j+1))*32*2^j ≤ I := by
  have a := h (8+2*j)
  have b := h (8+2*j+1)
  rw [even,pow_add,pow_mul,show (2:ℕ)^8 = 256 by decide] at a
  rw [odd,pow_succ,pow_succ,pow_add,pow_mul,show (2:ℕ)^8 = 256 by decide] at b
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*2^j by positivity)
  rw [show (2^2)^j = 2^j * 2^j by rw [← pow_add,← two_mul,pow_mul]] at a b
  nlinarith only [a,b]

theorem flags (H : ℕ) (low : ∀ r < 8, f r = 0)
    (high : ∀ r, f r * 2^r ≤ I*(4*target r)) :
    16*(∑ r ∈ range H, f r) ≤ I := by
  have aux (j : ℕ) : 16*(∑ r ∈ range (8+2*j), f r)*2^j + I ≤ I*2^j := by
    induction j with
    | zero =>
      simp only [Nat.mul_zero,add_zero,pow_zero,mul_one]
      rw [sum_eq_zero (fun i hi => low i (mem_range.mp hi))];simp
    | succ j ih =>
      rw [show 8+2*(j+1) = 8+2*j+1+1 by omega,sum_range_succ,sum_range_succ,pow_succ]
      linarith only [ih,scaled_pair high j]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos H)
  have sub : range H ⊆ range (8+2*H) := range_mono (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
    (sum_le_sum_of_subset sub))).trans ((Nat.le_add_right _ I).trans (aux H))

/-- A finite weighted geometric sum for all queue costs. -/
theorem weighted (H : ℕ) (bound : ∀ r, f r * target r ≤ I) :
    ∑ r ∈ range H, (r+1)*f r ≤ 128*I := by
  let a := fun r => (r+1)*f r
  have base : ∑ r ∈ range 8, a r ≤ 64*I := by
    apply le_trans (b := ∑ _ ∈ range 8, 8*I)
    · apply sum_le_sum
      intro r hr
      have x := (Nat.le_mul_of_pos_right (f r) (Nat.two_pow_pos ((r-7)/2))).trans (bound r)
      exact Nat.mul_le_mul (mem_range.mp hr) x
    · rw [sum_const,card_range,smul_eq_mul];omega
  have aux (j : ℕ) :
      (∑ r ∈ range (8+2*j), a r)*2^j + (8*j+46)*I ≤ 128*I*2^j := by
    induction j with
    | zero => simp;omega
    | succ j ih =>
      have x := bound (8+2*j)
      have y := bound (8+2*j+1)
      rw [even] at x
      rw [odd,pow_succ,← mul_assoc] at y
      have z : f (8+2*j+1)*2^j ≤ I := by omega
      rw [show 8+2*(j+1) = 8+2*j+1+1 by omega,sum_range_succ,sum_range_succ,pow_succ]
      unfold a at *
      linarith only [ih, Nat.mul_le_mul_left (8+2*j+1) x,
        Nat.mul_le_mul_left (8+2*j+1+1) z]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos H)
  exact (Nat.mul_le_mul_right _ (sum_le_sum_of_subset (range_mono
    (show H ≤ 8+2*H by omega)))).trans ((Nat.le_add_right _ _).trans (aux H))
end Dag.Heap
