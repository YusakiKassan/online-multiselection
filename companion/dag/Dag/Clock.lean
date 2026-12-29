import Dag.Prices

/-! Proposition 7. Deadlines and accounting for the open groups. -/
namespace Dag.Clock
open Finset
variable {V : Type*}

theorem window (S : ℕ → ℕ) (mono : StrictMono S) {c D u v z : ℕ}
    (big : 8 ≤ D) (index : u = c + D) (sentinel : u ≤ z+1)
    (mid : S (c+D/2) < v) (upper : v < S u) :
    let w := 2^(D.log2-3)
    let h := c/w
    h*w ≤ c ∧ c < (h+1)*w ∧ (h+8)*w ≤ u ∧ u < (h+17)*w ∧
      (h+1)*w ≤ z ∧ S ((h+1)*w) < v ∧ v < S u := by
  let w := 2^(D.log2-3)
  let h := c/w
  have hi := Nat.lt_log2_self (n := D)
  have lo := Nat.log2_self_le (show D ≠ 0 by omega)
  have le : 3 ≤ D.log2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show D.log2+1 ≤ 3 by omega)
    omega
  have e : 2^D.log2 = w*8 := by
    unfold w
    exact (show 2^(D.log2 - 3)*2^3 = 2^D.log2 by rw [← pow_add,Nat.sub_add_cancel le]).symm
  rw [pow_succ,e] at hi
  rw [e] at lo
  have a : h*w ≤ c := Nat.div_mul_le_self _ _
  have b : c < (h+1)*w := (Nat.div_lt_iff_lt_mul (by unfold w; positivity)).mp (Nat.lt_succ_self h)
  dsimp only
  change h*w ≤ c ∧ c < (h+1)*w ∧ (h+8)*w ≤ u ∧ u < (h+17)*w ∧
    (h+1)*w ≤ z ∧ S ((h+1)*w) < v ∧ v < S u
  simp only [add_mul,one_mul] at b ⊢
  refine ⟨a,b,by omega,by omega,by omega,?_,upper⟩
  exact (mono.monotone (show h*w+w ≤ c+D/2 by omega)).trans_lt mid

/-- Each element of V denotes the unique chain node allocated to an
activated member. Times index batch boundaries, not individual labels. -/
structure Timeline (V : Type*) where
  sample : ℕ → ℕ
  clock : ℕ → ℕ
  cut : ℕ → ℕ
  deadline : V → ℕ
  entered : V → ℕ
  increasing : Monotone cut
  count : ∀ t d, d ≤ clock t ↔ sample d ≤ cut t

namespace Timeline
variable (s : Timeline V)
def openAt (t : ℕ) (v : V) := s.entered v ≤ t ∧ s.clock t < s.deadline v
def chain (all : Finset V) (t : ℕ) := all.filter fun v =>
  s.entered v ≤ t ∧ s.clock t < s.deadline v ∧ s.sample (s.deadline v) ≤ s.cut (t+1)

theorem closes {all : Finset V} {v : V} {t : ℕ} (h : v ∈ s.chain all t) :
    s.cut t < s.sample (s.deadline v) ∧ s.deadline v ≤ s.clock (t+1) := by
  obtain ⟨_,_,lo,hi⟩ := mem_filter.mp h
  exact ⟨lt_of_not_ge (fun e => lo.not_ge ((s.count _ _).mpr e)),(s.count _ _).mpr hi⟩

theorem whole {all : Finset V} {t d : ℕ} (key : s.sample d ≤ s.cut (t+1)) :
    ∀ v ∈ all, s.openAt t v → s.deadline v = d → v ∈ s.chain all t := by
  rintro v hv ⟨a,b⟩ rfl
  exact mem_filter.mpr ⟨hv,a,b,key⟩

theorem total_chain [DecidableEq V] (all : Finset V) (T : ℕ) :
    ∑ t ∈ range T, (s.chain all t).card ≤ all.card := by
  have one {a b} (lt : a < b) : Disjoint (s.chain all a) (s.chain all b) := by
    apply disjoint_left.mpr
    intro v x y
    exact (s.closes y).1.not_ge (((s.count _ _).mp (s.closes x).2).trans (s.increasing lt))
  have dis : (↑(range T) : Set ℕ).PairwiseDisjoint (s.chain all) :=
    fun _ _ _ _ ne => (lt_or_gt_of_ne ne).elim one fun e => (one e).symm
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
end Timeline

theorem live_slots (H c : ℕ) (width : ℕ → ℕ) (groups : Finset (ℕ × ℕ))
    (live : ∀ g ∈ groups, g.1 < H ∧ g.2 * width g.1 ≤ c ∧ c < (g.2+17)*width g.1) :
    groups.card ≤ H * 17 := by
  let slot := fun g : ℕ × ℕ => (g.1,g.2 % 17)
  have inj : Set.InjOn slot ↑groups := by
    rintro ⟨j,a⟩ ha ⟨k,b⟩ hb eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    obtain ⟨_,a1,a2⟩ := live _ ha
    obtain ⟨_,b1,b2⟩ := live _ hb
    change a % 17 = b % 17 at e
    have x : a < b+17 := lt_of_not_ge fun h => b2.not_ge ((Nat.mul_le_mul_right _ h).trans a1)
    have y : b < a+17 := lt_of_not_ge fun h => a2.not_ge ((Nat.mul_le_mul_right _ h).trans b1)
    exact Prod.ext rfl (by dsimp; omega)
  have maps : Set.MapsTo slot ↑groups ↑(range H ×ˢ range 17) :=
    fun _ h => mem_product.mpr ⟨mem_range.mpr (live _ h).1,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  simpa using card_le_card_of_injOn slot maps inj

/-- No active-hit witness is required in the group tournament. -/
theorem prefix_rank [DecidableEq V] (front real paths chain top : Finset V) (b H C : ℕ)
    (hits : real.card = b) (join : top.card ≤ 34*H + 1)
    (extra : V → Finset V) (degree : ∀ v, (extra v).card ≤ C)
    (cover : ∀ x ∈ front, ∃ v ∈ real ∪ paths ∪ chain ∪ top, x = v ∨ x ∈ extra v) :
    front.card ≤ (b + paths.card + chain.card + 34*H + 1) * (C+1) := by
  let A := real ∪ paths ∪ chain ∪ top
  have sub : front ⊆ A.biUnion (fun v => insert v (extra v)) := by
    intro x hx
    obtain ⟨v,hv,e⟩ := cover _ hx
    exact mem_biUnion.mpr ⟨v,hv,mem_insert.mpr e⟩
  have bound : A.card ≤ b + paths.card + chain.card + 34*H + 1 := by
    have := card_union_le real paths
    have := card_union_le (real ∪ paths) chain
    have := card_union_le (real ∪ paths ∪ chain) top
    unfold A
    omega
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right (C+1) bound)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (card_insert_le _ _).trans (Nat.add_le_add_right (degree i) _)
end Dag.Clock
