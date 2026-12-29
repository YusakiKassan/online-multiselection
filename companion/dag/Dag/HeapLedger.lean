import Dag.HeapBudget

/-! A ledger of temporary queue nodes and refill calls. Ghost sets of
insertion identities are retained even after the queue deletes a node. -/
namespace Dag.Heap
open Finset
variable {V : Type*} [DecidableEq V]

inductive Carries : ℕ → Finset V → Prop
  | item (x : V) : Carries 0 {x}
  | link {r A B} : Carries r A → Carries r B → Disjoint A B → Carries (r+1) (A ∪ B)

theorem Carries.size {r} {S : Finset V} (h : Carries r S) : S.card = 2^r := by
  induction h with
  | item => simp
  | link _ _ d ih ik => rw [card_union_of_disjoint d,ih,ik,pow_succ];omega

structure Ledger (seen flags : Finset V) where
  H : ℕ
  nodes : ℕ → Finset ℕ
  history : ℕ → ℕ → Finset V
  lists : ℕ → ℕ → Finset V
  created : ∀ r a, a ∈ nodes r → Carries r (history r a)
  unique : ∀ r, (↑(nodes r) : Set ℕ).PairwiseDisjoint (history r)
  used : ∀ r a, a ∈ nodes r → history r a ⊆ seen
  bags : ∀ r a, a ∈ nodes r → Bag r (lists r a).card
  high : ∀ i ∈ flags, ∃ r < H, 8 ≤ r ∧ ∃ a ∈ nodes r, i ∈ lists r a

variable {seen marked : Finset V}

theorem disjoint_charge (A : Finset ℕ) (members : ℕ → Finset V) (s : ℕ)
    (dis : (↑A : Set ℕ).PairwiseDisjoint members)
    (sub : ∀ a ∈ A, members a ⊆ seen)
    (size : ∀ a ∈ A, s ≤ (members a).card) :
    A.card * s ≤ seen.card := by
  have h := card_le_card (biUnion_subset.mpr sub)
  rw [card_biUnion dis] at h
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum size).trans h

namespace Ledger
variable (L : Ledger seen marked)

theorem nodes_bound (r : ℕ) : (L.nodes r).card * 2^r ≤ seen.card :=
  disjoint_charge _ _ _ (L.unique r) (L.used r) fun a h => (L.created r a h).size.ge

def held (r : ℕ) := if 8 ≤ r then (L.nodes r).biUnion (L.lists r) else ∅

theorem rank_bound (r) : (L.held r).card * 2^r ≤ seen.card * (4*target r) := by
  unfold held
  split
  · have le : ((L.nodes r).biUnion (L.lists r)).card ≤ (L.nodes r).card * (4*target r) := by
      rw [← smul_eq_mul,← sum_const]
      exact card_biUnion_le.trans (sum_le_sum fun a ha => (L.bags _ _ ha).bound.trans (cap r))
    apply (Nat.mul_le_mul_right _ le).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (L.nodes_bound r)
  · simp

include L in
theorem flag_bound : 16*marked.card ≤ seen.card := by
  have sub : marked ⊆ (range L.H).biUnion L.held := by
    intro i hi
    obtain ⟨r,hr,h,a,ha,he⟩ := L.high _ hi
    exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,by
      rw [held,if_pos h];exact mem_biUnion.mpr ⟨_,ha,he⟩⟩
  apply (Nat.mul_le_mul_left 16 ((card_le_card sub).trans card_biUnion_le)).trans
  exact flags _ (fun r hr => by simp [held,hr.not_ge]) L.rank_bound

/-- ids of refills reaching target, with a disjoint set of items for each -/
structure Refills (L : Ledger seen marked) where
  full : ℕ → Finset ℕ
  receipts : ℕ → ℕ → Finset V
  used : ∀ r a, a ∈ full r → receipts r a ⊆ seen
  enough : ∀ r a, a ∈ full r → target r ≤ (receipts r a).card
  once : ∀ r, (↑(full r) : Set ℕ).PairwiseDisjoint (receipts r)
  short : ℕ → Finset ℕ
  charge : ℕ → ℕ → ℕ × Bool
  exhausted : ∀ r a, a ∈ short r → (charge r a).1 ∈ L.nodes r
  final : ∀ r, Set.InjOn (charge r) ↑(short r)

variable {L}
def Refills.cost (C : L.Refills) :=
  ∑ r ∈ range L.H, (r+1)*((C.full r).card + (C.short r).card + (L.nodes r).card)

theorem Refills.linear (C : L.Refills) : C.cost ≤ 512 * seen.card := by
  have a (r) := disjoint_charge _ _ _ (C.once r) (C.used r) (C.enough r)
  have b (r) : (C.short r).card ≤ (L.nodes r).card * 2 := by
    have maps : Set.MapsTo (C.charge r) ↑(C.short r) ↑(L.nodes r ×ˢ (univ : Finset Bool)) :=
      fun _ h => mem_product.mpr ⟨C.exhausted r _ h,mem_univ _⟩
    simpa using card_le_card_of_injOn _ maps (C.final r)
  have d (r) : (L.nodes r).card * target r ≤ seen.card :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (r-7)/2 ≤ r by omega))).trans (L.nodes_bound r)
  have all (r) : ((C.full r).card + (C.short r).card + (L.nodes r).card)*target r ≤
      4*seen.card := by
    rw [add_mul,add_mul]
    have e := Nat.mul_le_mul_right (target r) (b r)
    rw [mul_right_comm] at e
    have := a r
    have := d r
    omega
  exact (weighted L.H all).trans_eq (by ring)
end Ledger

theorem expansion {D A : Finset V} (L : Ledger seen marked)
    (pushed : A ⊆ D ∪ marked) (children : seen.card ≤ 1+2*A.card) :
    16*marked.card ≤ seen.card ∧ 7*seen.card ≤ 8*(1+2*D.card) := by
  have f := L.flag_bound
  have := (card_le_card pushed).trans (card_union_le _ _)
  exact ⟨f,by omega⟩
end Dag.Heap
