import Dag.Generated

/-! Keep the candidate list with multiplicity until all caps have
been tested. A non-root stop contributes at most one entry. -/
namespace Dag.Compression
open Finset
noncomputable section
variable {V R : Type*} {rank : V → ℕ} {ps : List (V × V)}
  [Fintype R] [DecidableEq V]

def line : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: zs => (x,y) :: line (y :: zs)

theorem line_spec (xs : List V) :
    (line xs).toFinset = chain xs ∧ (line xs).length = xs.length - 1 := by
  induction xs with
  | nil => simp [line,chain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [line,chain]
    | cons y ys =>
      rw [line,chain,List.toFinset_cons,List.length_cons,ih.1,ih.2]
      simp

namespace Merges
variable (F : Merges R rank ps)
def extra (H) := ((F.nonroots H).toList.map F.endpoints).filter (fun e => decide (e.1 ≠ e.2))
def raw (H) (roots : List V) := ps ++ line roots ++ F.extra H

theorem raw_set (H) (roots : List V) : (F.raw H roots).toFinset = F.result H roots := by
  have eq : (F.extra H).toFinset = F.bridges H := by
    ext e
    simp [extra,bridges]
  simp only [raw,List.toFinset_append,eq,(line_spec _).1,result]

theorem raw_size (H) (roots : List V) :
    (F.raw H roots).length ≤ ps.length + (roots.length-1) + ∑ t ∈ range H, (F.losses t).card := by
  rw [raw,List.length_append,List.length_append,(line_spec _).2]
  apply Nat.add_le_add_left
  apply (List.length_filter_le _ _).trans
  rw [List.length_map,length_toList]
  exact F.stop_bound H
end Merges

namespace Build.Run
variable [Nonempty V] (p : Run R rank)
def count (t) (b) := ((p.state t).live b).card
def actual (xs : List V) := p.forest.raw p.H (p.forest.roots p.H xs)

theorem static {b t} (ne : b ≠ direction t) : p.count (t+1) b = p.count t b := by
  have e : (p.state (t+1)).live b = (p.state t).live b := by
    ext a
    rw [State.live_iff,State.live_iff]
    simp only [state,advance,step,if_neg ne]
    exact exists_congr fun r => by cases (p.state t).own b r <;> simp
  rw [count,e];rfl

theorem ledger (T) :
    (∑ t ∈ range (2*T), (p.N t).active.card) =
      ∑ t ∈ range T, (p.count (2*t) false + p.count (2*t) true) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,add_assoc]
    have a : direction (2*t) = false := by simp [direction]
    have b : direction (2*t+1) = true := by simp [direction,Nat.add_mod]
    rw [← p.static (t := 2*t) (b := true) (by simp [a])]
    simp only [N,a,b];rfl

theorem actual_size {xs : List V} (nd : xs.Nodup) {T} (e : p.H = 2*T) :
    (p.actual xs).length ≤
      (∑ t ∈ range T, (p.count (2*t) false + p.count (2*t) true)) +
      (p.count (2*T) false + p.count (2*T) true) +
      ∑ t ∈ range (2*T), (p.forest.losses t).card := by
  have log := p.log_size
  rw [e,p.ledger] at log
  apply (p.forest.raw_size _ _).trans
  rw [← e]
  exact Nat.add_le_add (Nat.add_le_add log
    ((Nat.sub_le _ _).trans ((p.forest.roots_bound _ nd).trans
      (Nat.add_le_add (p.root_side false) (p.root_side true))))) le_rfl

variable [Fintype V]
theorem raw_correct {xs : List V} {es : List (V × V)}
    (q : Run R (fun x => xs.idxOf x)) (h : Extension (records es) xs)
    (he : ∀ e ∈ es, ∃ r, q.input r = e) (abort : Bool) :
    Correct (records es) xs (select xs es (if abort then none else some (q.actual xs))) := by
  cases abort
  · apply select_correct h
    intro out eq
    obtain rfl := Option.some.inj eq
    rw [actual,Merges.raw_set]
    have sorted : (q.forest.roots q.H xs).Pairwise fun x y => xs.idxOf x < xs.idxOf y :=
      h.ranked.filter _
    refine ⟨q.forest.increasing_result sorted q.inj _,?_⟩
    intro x y hxy
    obtain ⟨r,hr⟩ := he _ hxy
    have cover := q.forest.route sorted q.inj (q.forest.final_keys h q.H) r
    change q.forest.input r = (x,y) at hr
    rw [hr] at cover
    exact cover
  · exact fallback_correct h
end Build.Run
end
end Dag.Compression
