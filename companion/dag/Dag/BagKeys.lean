import Dag.HeapSelect

/-! Queue bag invariants for full splices and extractions. The
representative kept after a deletion need not still occur in the bag. -/
namespace Dag.Heap
open Finset
variable {V : Type*} [DecidableEq V] {rank : V → ℕ}

theorem Bag.down {r d} (h : Bag r d) {e} (le : e ≤ d) : Bag r e := by
  induction h generalizing e with
  | leaf =>
    rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
    · exact .empty _
    · exact .leaf
  | empty r => rw [Nat.eq_zero_of_le_zero le];exact .empty _
  | @splice r a b x lt y ia ib =>
    by_cases small : e ≤ a
    · exact ia small
    have z := Bag.splice x lt (ib (show e-a ≤ b by omega))
    rwa [Nat.add_sub_of_le (by omega : a ≤ e)] at z

inductive Load (rank : V → ℕ) : ℕ → Finset V → ℕ → Prop
  | singleton (x) : Load rank 0 {x} (rank x)
  | empty (r k) : Load rank r ∅ k
  | splice {r A B u v} (prev : Load rank (r+1) A u)
      (below : A.card < target (r+1)) (next : Load rank r B v)
      (moved : B.Nonempty) (disjoint : Disjoint A B) (rise : A.Nonempty → u ≤ v) :
      Load rank (r+1) (A ∪ B) v
  | pop {r A k} (prev : Load rank r A k) (x : V) : Load rank r (A.erase x) k

namespace Load
variable {r u : ℕ} {A : Finset V}

theorem shape (h : Load rank r A u) : Bag r A.card := by
  induction h with
  | singleton => rw [card_singleton];exact .leaf
  | empty => rw [card_empty];exact .empty _
  | splice _ lt _ _ dis _ ia ib => rw [card_union_of_disjoint dis];exact .splice ia lt ib
  | pop _ _ ih => exact ih.down (card_le_card (erase_subset _ _))

theorem key (h : Load rank r A u) (x : V) (hx : x ∈ A) :
    rank x ≤ u ∧ (r ≤ 7 → rank x = u) := by
  induction h with
  | singleton => simp_all
  | empty => simp at hx
  | @splice r A B k v _ lt _ _ _ up ia ib =>
    rcases mem_union.mp hx with ha | hb
    · refine ⟨(ia ha).1.trans (up ⟨x,ha⟩),?_⟩
      intro low
      have : target (r+1) = 1 := by rw [target,Nat.sub_eq_zero_of_le low];rfl
      have := card_pos.mpr (show A.Nonempty from ⟨x,ha⟩)
      omega
    · exact ⟨(ib hb).1,fun low => (ib hb).2 (by omega)⟩
  | pop _ _ ih => exact ih (mem_erase.mp hx).2
end Load

/-- A short nonempty refill leaves no child for the following call.
An empty refill is terminal. Time orders calls at this rank. -/
structure Calls {seen marked : Finset V} (L : Ledger seen marked) where
  events : ℕ → Finset ℕ
  node : ℕ → ℕ → ℕ
  existsNode : ∀ r t, t ∈ events r → node r t ∈ L.nodes r
  moved : ℕ → ℕ → Finset V
  inserted : ∀ r t, t ∈ events r → moved r t ⊆ seen
  upward : ∀ r t, t ∈ events r → ∀ u, u ∈ events r → t < u → Disjoint (moved r t) (moved r u)
  exhausted : ∀ r t, t ∈ events r → ∀ u, u ∈ events r → t < u → node r t = node r u →
    (moved r t).card < target r → (moved r t).Nonempty ∧ moved r u = ∅

namespace Calls
variable {seen marked : Finset V} {L : Ledger seen marked} (c : Calls L)

def receipts : L.Refills where
  full r := (c.events r).filter (fun t => target r ≤ (c.moved r t).card)
  receipts := c.moved
  used r t h := c.inserted r t (mem_filter.mp h).1
  enough _ _ h := (mem_filter.mp h).2
  once := by
    intro r t ht u hu ne
    have a := (mem_filter.mp ht).1
    have b := (mem_filter.mp hu).1
    exact (lt_or_gt_of_ne ne).elim (c.upward r t a u b) (fun lt => (c.upward r u b t a lt).symm)
  short r := (c.events r).filter (fun t => ¬ target r ≤ (c.moved r t).card)
  charge r t := (c.node r t,decide ((c.moved r t).card = 0))
  exhausted r t h := c.existsNode r t (mem_filter.mp h).1
  final := by
    intro r t ht u hu eq
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨d,e⟩ := mem_filter.mp hu
    simp only [Prod.mk.injEq,decide_eq_decide] at eq
    rcases lt_trichotomy t u with lt | same | gt
    · obtain ⟨nz,z⟩ := c.exhausted r t a u d lt eq.1 (by omega)
      exact False.elim ((card_pos.mpr nz).ne' (eq.2.mpr (by rw [z,card_empty])))
    · exact same
    · obtain ⟨nz,z⟩ := c.exhausted r u d t a gt eq.1.symm (by omega)
      exact False.elim ((card_pos.mpr nz).ne' (eq.2.mp (by rw [z,card_empty])))

def work := ∑ r ∈ range L.H, (r+1)*((c.events r).card + (L.nodes r).card)

theorem paid : c.work = c.receipts.cost := by
  unfold work Ledger.Refills.cost
  refine sum_congr rfl fun r _ => ?_
  simp only [receipts,filter_card_add_filter_neg_card_eq_card]

theorem linear : c.work ≤ 512*seen.card := c.paid.trans_le c.receipts.linear
end Calls

theorem Driver.measured [Fintype V] {B : Binary V} {Q : Type*} (M : Driver B Q)
    {k} (kp : 0 < k) (kn : k ≤ Fintype.card V) (calls : Calls (M.finish k).ledger) (c : ℕ) :
    let s := M.finish k
    First B univ k (select B s.seen k) ∧ s.seen.card ≤ 4*k ∧
    2*s.opened.card + s.ticks + calls.work + c*s.seen.card ≤ (2061+4*c)*k := by
  rw [calls.paid]
  exact M.linear kp kn calls.receipts c
end Dag.Heap
