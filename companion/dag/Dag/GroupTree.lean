import Dag.ClockTotal

/-! Charge the whole binary tournament joining active groups. Include
its leaf slots and one common root, even if the batch hits no group. -/
namespace Dag.Clock
open Finset
variable {V : Type*}

inductive Join where
  | slot (id : ℕ × ℕ)
  | branch (l r : Join)

def Join.ids : Join → List (ℕ × ℕ)
  | slot id => [id]
  | branch l r => l.ids ++ r.ids

def Join.nodes : Join → ℕ
  | slot _ => 1
  | branch l r => 1 + l.nodes + r.nodes

theorem Join.full (s : Join) : s.nodes + 1 = 2*s.ids.length := by
  induction s with
  | slot => rfl
  | branch l r a b => rw [nodes,ids,List.length_append];omega

def groups : Option Join → List (ℕ × ℕ)
  | none => []
  | some s => s.ids

def withRoot : Option Join → ℕ
  | none => 1
  | some s => 1 + s.nodes

structure Live (H c : ℕ) (width : ℕ → ℕ) (s : Option Join) : Prop where
  once : (groups s).Nodup
  window : ∀ g ∈ groups s, g.1 < H ∧ g.2*width g.1 ≤ c ∧ c < (g.2+17)*width g.1

theorem Live.bound {H c width s} (h : Live H c width s) : withRoot s ≤ 34*H+1 := by
  have n := live_slots H c width (groups s).toFinset
    (fun g hg => h.window g (List.mem_toFinset.mp hg))
  rw [List.toFinset_card_of_nodup h.once] at n
  cases s with
  | none => simp [withRoot]
  | some s => rw [groups] at n;rw [withRoot];have := s.full;omega

variable [DecidableEq V]
structure View (s : Timeline V) (all : Finset V) (t b H C : ℕ) where
  front : Finset V
  real : Finset V
  paths : Finset V
  top : Finset V
  attach : V → Finset V
  tree : Option Join
  width : ℕ → ℕ
  live : Live H (s.clock t) width tree
  share : top.card ≤ withRoot tree
  hits : real.card = b
  degree : ∀ x, (attach x).card ≤ C
  cover : ∀ x ∈ front, ∃ v ∈ real ∪ paths ∪ s.chain all t ∪ top, x = v ∨ x ∈ attach v

theorem View.rank {s : Timeline V} {all : Finset V} {t b H C}
    (v : View s all t b H C) : v.front.card ≤
      (b + v.paths.card + (s.chain all t).card + 34*H+1)*(C+1) :=
  prefix_rank _ _ _ _ _ _ _ _ v.hits (v.share.trans v.live.bound) _ v.degree v.cover

/- The right path estimate is derived for each batch and summed, with
the number of lists never entering the multiplier. -/
noncomputable section
variable {X Y : Type*} [DecidableEq Y]
structure Closed (X Y : Type*) [DecidableEq Y] (b : ℕ) where
  hits : Finset X
  k : X → ℕ
  δ : X → ℕ
  paths : OrderedPaths hits k Y
  levels : ℕ
  num : hits.card ≤ b
  pos : ∀ i ∈ hits, k i ≤ δ i + b

def Closed.nodes {b} (d : Closed X Y b) :=
  ((range d.levels).biUnion fun r => d.hits.biUnion (d.paths.visit r)).card + d.hits.card
def Closed.price {b} (d : Closed X Y b) := ∑ i ∈ d.hits, logPlus (d.δ i) b

theorem Closed.batch {b} (d : Closed X Y b) (hb : 0 < b) :
    (d.nodes:ℝ) ≤ 17*b + 4*d.price := by
  rw [nodes,Nat.cast_add]
  exact d.paths.pack.closed hb d.levels d.δ d.num d.pos

theorem combined (s : Timeline V) (all : Finset V) (T H n c m z : ℕ)
    (b : ℕ → ℕ) (small : all.card ≤ n) (total : ∑ t ∈ range T, b t = n)
    (large : ∀ t ∈ range T, H+1 ≤ b t) (hn : 1 ≤ n)
    (v : ∀ t, View s all t (b t) H c) (d : ∀ t, Closed X Y (b t))
    (left : ℕ → ℕ) (A cost : ℝ) (ap : 0 ≤ A)
    (leftBound : ((∑ t ∈ range T, left t : ℕ):ℝ) ≤ 40*n + 4*A)
    (split : ∀ t ∈ range T, (v t).paths.card ≤ left t + (d t).nodes)
    (ops : cost ≤ n + (m:ℝ) + (z+1)*Real.logb 2 (2*n) +
      ((∑ t ∈ range T, (v t).front.card : ℕ):ℝ)) :
    cost ≤ 94*(c+1 : ℝ)*(n + (m:ℝ) + (z+1)*Real.logb 2 (2*n) + A +
      ∑ t ∈ range T, (d t).price) := by
  have r := rank_total s all T H n c b (fun t => (v t).front.card) (fun t => (v t).paths.card)
    small total large (fun t _ => (v t).rank)
  refine accounting _ _ _ _ _ _ _ _ _ _ ap ?_ r _ ((∑ t ∈ range T, (d t).nodes : ℕ):ℝ)
    ?_ leftBound ?_ ops hn
  · exact sum_nonneg fun t _ => sum_nonneg fun _ _ => le_max_left _ _
  · rw [← Nat.cast_add,← sum_add_distrib]
    exact Nat.cast_le.mpr (sum_le_sum split)
  · have h := sum_le_sum (s := range T) fun t ht => (d t).batch (by have := large t ht;omega)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,total] at h
    exact h
end
end Dag.Clock
