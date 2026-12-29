import Dag.Experiment

/-! The four budget tests on the generated forests and the list of
emissions with multiplicity. The tape law is finite. -/
namespace Dag.Compression.Build
open Finset Real
noncomputable section
variable {V R Ω : Type*} [Fintype R] [DecidableEq V] [Nonempty V] [Fintype V]
  {rank : V → ℕ} [Fintype Ω] [DecidableEq Ω] {μ : Law Ω} {T : ℕ}

structure Experiment (μ : Law Ω) (p : Ω → Run R rank) (T : ℕ) where
  horizon : ∀ w, (p w).H = 2*T
  capacity : ∀ w, Fintype.card R ≤ (p w).D * Fintype.card V
  left : ∀ t < T, Refresh μ p t (2*t)
  right : ∀ t < T, Refresh μ p t (2*t+1)

namespace Experiment
variable {p : Ω → Run R rank} (s : Experiment μ p T)

def counts (p : Ω → Run R rank) (t : ℕ) (b : Bool) (w : Ω) : ℝ := (p w).count (2*t) b

omit [Fintype V] [Fintype Ω] [DecidableEq Ω] in
theorem even (p : Ω → Run R rank) (t) :
    Refresh.Match p (2*t) (counts p t false) (counts p t true) (counts p (t+1) false) where
  here w := by simp [counts,direction]
  there w := by simp [counts,Run.count,Run.pool,direction]
  next w := by
    unfold counts
    rw [show 2*(t+1) = 2*t+1+1 by omega,(p w).static (by simp [direction,Nat.add_mod])]
    simp [direction]

omit [Fintype V] [Fintype Ω] [DecidableEq Ω] in
theorem odd (p : Ω → Run R rank) (t) :
    Refresh.Match p (2*t+1) (counts p t true) (counts p (t+1) false) (counts p (t+1) true) where
  here w := by simp [counts,direction,Nat.add_mod,(p w).static (t := 2*t) (b := true) (by simp [direction])]
  there w := by
    unfold counts
    rw [show 2*(t+1) = 2*t+1+1 by omega,(p w).static (by simp [direction,Nat.add_mod])]
    simp [Run.count,Run.pool,direction,Nat.add_mod]
  next w := by simp [counts,direction,Nat.add_mod,show 2*(t+1) = 2*t+1+1 by omega]

def process (s : Experiment μ p T) :
    Process μ (fun w => (p w).forest) (Fintype.card V) T where
  left t := counts p t false
  right t := counts p t true
  sampleR t w := (p w).samples (2*t)
  sampleL t w := (p w).samples (2*t+1)
  left0 w := by unfold counts; exact_mod_cast (p w).original (s.capacity w) false
  right0 w := by unfold counts; exact_mod_cast (p w).original (s.capacity w) true
  nonneg t w := ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  even t ht := (s.left t ht).half (even p t)
  odd t ht := (s.right t ht).half (odd p t)

def traces {J : ℝ} (limit : ∀ w, ((p w).cap T : ℝ) ≤ J) :
    s.process.Traces (Fintype.card R) J where
  lscan t w := (p w).scanned (2*t)
  rscan t w := (p w).scanned (2*t+1)
  even t ht := (s.left t ht).lists (even p t) s.horizon s.capacity limit
  odd t ht := (s.right t ht).lists (odd p t) s.horizon s.capacity limit

theorem charge {xs : List V} (nd : xs.Nodup) (w : Ω) :
    (((p w).actual xs).length : ℝ) ≤ s.process.charged w := by
  have h := Nat.cast_le (α := ℝ) |>.mpr ((p w).actual_size nd (s.horizon w))
  rw [Nat.cast_add,Process.regroup (F := fun w => (p w).forest) w T] at h
  simp only [Nat.cast_add,Nat.cast_sum] at h
  exact h

include s in
theorem mean {xs : List V} (nd : xs.Nodup) :
    μ.mean (fun w => (((p w).actual xs).length : ℝ)) ≤ 74*(Fintype.card V : ℝ) :=
  s.process.rounds.mean_output _ (by positivity) s.process.loss_step _ (s.charge nd)

def pass (xs : List V) (h : ℝ) (w : Ω) :=
  s.process.rounds.work w ≤ 256*(Fintype.card V : ℝ) ∧
    (∑ t ∈ range T, ((t:ℝ)+1)*((p w).scanned (2*t) + (p w).scanned (2*t+1))) ≤
      64*(Fintype.card R : ℝ) ∧
    h*s.process.rootCount w ≤ 64*(Fintype.card V : ℝ) ∧
    ((p w).actual xs).length ≤ 256*Fintype.card V

theorem tail {xs : List V} (nd : xs.Nodup) {h x : ℝ} (xp : 0 < x)
    (l : Process.Large (Fintype.card V) (Fintype.card R) (x^2) h T)
    (eq : (Fintype.card V : ℝ) = x^3) (budget : (6:ℝ)*T ≤ exp (x/(32768*h^16)))
    (limit : ∀ w, ((p w).cap T : ℝ) ≤ 8*h^4) :
    μ.mass (exceptionSet fun w => ¬ s.pass xs h w) ≤ exp (-(x/(32768*h^16))) := by
  classical
  apply le_trans _ (Process.exponential xp l eq budget (s.traces limit))
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => μ.nonneg i)
  intro w hw
  have mem (P : Ω → Prop) : w ∈ exceptionSet P ↔ P w := by simp [exceptionSet]
  refine (mem _).mpr fun good => (mem _).mp hw ⟨good.1,good.2.1,good.2.2.1,?_⟩
  exact_mod_cast (s.charge nd w).trans good.2.2.2
end Experiment
end
end Dag.Compression.Build
