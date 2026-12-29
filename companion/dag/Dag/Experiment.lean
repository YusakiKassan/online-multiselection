import Dag.Incidence

/-! Input to the finite probability theorem. Refresh changes the current
draw without changing the pre-step state. No conditions about the new
cluster count, the chosen parents or loss statistics are required. -/
namespace Dag.Compression.Build
open Finset
noncomputable section
variable {V R Ω : Type*} [Fintype R] [DecidableEq V] [Nonempty V]
  {rank : V → ℕ} [Fintype Ω] [DecidableEq Ω] {μ : Law Ω} {T : ℕ}

namespace Run
variable (p : Run R rank)
def pool (j) := (p.state j).live (!direction j)
def samples (j : ℕ) : ℝ := ((p.pool j).filter (fun i => p.draw j i)).card
def size (j i : ℕ) : ℝ := ((p.state j).inc (!direction j) i).card
def scanned (j : ℕ) : ℝ := ∑ i ∈ p.pool j, if p.draw j i then p.size j i else 0

theorem bounded {j} (ht : p.H = 2*T) (hj : j < 2*T) (b i) :
    ((p.state j).inc b i).card ≤ p.cap T := by
  have mono : Monotone p.cap := by
    apply monotone_nat_of_le_succ
    intro t
    rw [cap,cap,prod_range_succ,← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  let t := j/2
  have lt : t < T := by unfold t;omega
  rcases show j = 2*t ∨ j = 2*t+1 by unfold t;omega with h | h
  · rw [h]
    exact (p.per_round t (by omega) b i).trans (mono lt.le)
  rw [h]
  cases b
  · have z := p.growth (t := 2*t) (by omega) i (p.per_round t (by omega) _)
    have d : direction (2*t) = false := by simp [direction]
    rw [d,show 2*t/2 = t by omega] at z
    apply z.trans
    apply le_trans _ (mono (show t+1 ≤ T by omega))
    rw [cap,cap,prod_range_succ,mul_assoc]
  · rw [p.still (by simp [direction])]
    exact (p.per_round t (by omega) _ _).trans (mono lt.le)

theorem new_le {j t} (ht : j < p.H) (e : j/2 = t) {S : Finset ℕ}
    (x : Coins.Tape S (draws t)) (eq : p.draw j = Coins.draw x) :
    (p.count (j+1) (direction j) : ℝ) ≤ newCount (p.N j) x := by
  subst t
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨r,h⟩ := ((p.state _).live_iff _ _).mp hi
  change p.forest.owner (j+1) _ _ = _ at h
  rw [p.forest.evolve] at h
  obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp h
  have mem : a ∈ (p.N j).active := ((p.state j).live_iff _ _).mpr ⟨r,ha⟩
  rw [p.rule ht a mem,eq] at hp
  exact child_in_new_block _ _ mem hp
end Run

structure Refresh (μ : Law Ω) (p : Ω → Run R rank) (t j : ℕ) where
  step : j/2 = t
  before : ∀ w, j < (p w).H
  redraw : ∀ w, Coins.Tape ((p w).pool j) (draws t) → Ω
  possible : ∀ w, ∃ x, redraw w x = w
  balance : ∀ z, μ.mean (fun w => (Coins.law ((p w).pool j) (draws t)).mean
    (fun x => if redraw w x = z then 1 else 0)) = μ.weight z
  same : ∀ w x, (p (redraw w x)).state j = (p w).state j
  current : ∀ w x, (p (redraw w x)).draw j = Coins.draw x

namespace Refresh
variable {p : Ω → Run R rank} {t j : ℕ}
  {A B C : Ω → ℝ}

structure Match (p : Ω → Run R rank) (j : ℕ) (A B C : Ω → ℝ) : Prop where
  here : ∀ w, A w = (p w).count j (direction j)
  there : ∀ w, B w = ((p w).pool j).card
  next : ∀ w, C w = (p w).count (j+1) (direction j)

def half (s : Refresh μ p t j) (e : Match p j A B C) :
    Half μ (fun w => (p w).forest) t j A B C (fun w => (p w).samples j) where
  N w := (p w).N j
  pool w := (p w).pool j
  redraw := s.redraw
  possible := s.possible
  balance := s.balance
  current := e.here
  other := e.there
  updated w x := by
    rw [e.next,← show (p (s.redraw w x)).N j = (p w).N j by simp [Run.N,s.same]]
    exact (p _).new_le (s.before _) s.step x (s.current w x)
  sampled w x := by simp only [Run.samples,Run.pool,s.same,s.current]
  inside w a _ := (Run.state _ _).inside rank _ a
  choice w x := by
    have h := (p _).choice (s.before (s.redraw w x))
    rw [s.current,show (p (s.redraw w x)).N j = (p w).N j by simp [Run.N,s.same]] at h
    exact h

variable [Fintype V]
def lists (s : Refresh μ p t j) (e : Match p j A B C)
    (H : ∀ w, (p w).H = 2*T) (init : ∀ w, Fintype.card R ≤ (p w).D * Fintype.card V)
    {J : ℝ} (limit : ∀ w, ((p w).cap T : ℝ) ≤ J) :
    (s.half e).Lists (Fintype.card V) (Fintype.card R) J (fun w => (p w).scanned j) where
  length w := (p w).size j
  total w := by
    simp only [Run.size,← Nat.cast_sum]
    exact Nat.cast_le.mpr (((p w).state j).total _)
  bounded w i _ := ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr
    ((p w).bounded (H w) (by rw [← H w]; exact s.before w) _ i)).trans (limit w)⟩
  scanned w x := by simp only [half,Run.scanned,Coins.scan,Run.size,Run.pool,s.same,s.current]
  few w := by
    have h := ((p w).fewer j (!direction j)).trans ((p w).original (init w) _)
    change ((p w).count j (!direction j) : ℝ) ≤ _
    exact_mod_cast h
  left w x := by change A (s.redraw w x) = _; simp only [e.here,Run.count,s.same]
  right w x := by change B (s.redraw w x) = _; simp only [e.there,Run.pool,s.same]
  degree w a ha := (Nat.cast_le.mpr ((((p w).state j).forward rank _ a ha).trans
    ((p w).bounded (H w) (by rw [← H w];exact s.before w) _ a))).trans (limit w)
  incident w i _ := (Nat.cast_le.mpr ((((p w).state j).reverse rank _ i).trans
    ((p w).bounded (H w) (by rw [← H w];exact s.before w) _ i))).trans (limit w)
end Refresh
end
end Dag.Compression.Build
