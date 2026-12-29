import Dag.Raw
import Dag.Caps

/-! Each list contains precisely the still-owned records on its side.
It bounds both the forward degree and the reverse incidence. -/
namespace Dag.Compression.Build
open Finset
noncomputable section
variable {V R : Type*} [Fintype R]
namespace State
variable (s : State V R) (rank : V → ℕ) (b : Bool)
def inc (a : ℕ) := univ.filter fun r => s.own b r = some a

theorem total : ∑ a ∈ s.live b, (s.inc b a).card ≤ Fintype.card R := by
  classical
  have dis : (↑(s.live b) : Set ℕ).PairwiseDisjoint (s.inc b) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ h k => ne (Option.some.inj
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  rw [← card_biUnion dis]
  exact card_le_univ _

theorem forward (a) (ha : a ∈ s.live b) :
    (s.lists rank b).degree a ≤ (s.inc b a).card := by
  classical
  let n := s.lists rank b
  have sub : (range (n.degree a)).image (n.nbr a) ⊆
      (s.inc b a).image (fun r => (s.own (!b) r).getD 0) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have adj := (s.in_list rank b a _).mpr ⟨i,mem_range.mp hi,rfl⟩
    obtain ⟨r,hr,e⟩ := (mem_filter.mp adj).2.1
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e];rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injOn (n.unique a ha),card_range] at h

theorem reverse (x) : (Coins.adj (s.lists rank b) x).card ≤ (s.inc (!b) x).card := by
  classical
  have sub : Coins.adj (s.lists rank b) x ⊆
      (s.inc (!b) x).image (fun r => (s.own b r).getD 0) := by
    intro a ha
    obtain ⟨i,hi,hx⟩ := mem_image.mp (mem_filter.mp ha).2
    have adj := (s.in_list rank b a x).mpr ⟨i,mem_range.mp hi,hx⟩
    obtain ⟨r,hr,e⟩ := (mem_filter.mp adj).2.1
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,e⟩,by simp [hr]⟩
  exact (card_le_card sub).trans card_image_le

theorem inside (a) :
    (range ((s.lists rank b).degree a)).image ((s.lists rank b).nbr a) ⊆ s.live (!b) := by
  classical
  intro x hx
  obtain ⟨i,hi,e⟩ := mem_image.mp hx
  exact (mem_filter.mp ((s.in_list rank b a x).mpr ⟨i,mem_range.mp hi,e⟩)).1
end State

namespace Run
variable {rank : V → ℕ} [DecidableEq V] [Nonempty V] (p : Run R rank)

theorem original [Fintype V] (hc : Fintype.card R ≤ p.D * Fintype.card V) (b) :
    p.count 0 b ≤ 2*Fintype.card V := by
  have e : (p.state 0).live b = univ.image (leaf (p.endpoint b) rank p.D) := by
    ext a
    simp [State.live_iff,state]
  rw [count,e]
  exact leaves _ _ p.pos hc

theorem no_increase (t b) : p.count (t+1) b ≤ p.count t b := by
  have sub : (p.state (t+1)).live b ⊆
      ((p.state t).live b).image (fun i => (p.par t b i).getD 0) := by
    intro i hi
    obtain ⟨r,h⟩ := ((p.state _).live_iff _ _).mp hi
    change p.forest.owner (t+1) b r = _ at h
    rw [p.forest.evolve] at h
    obtain ⟨a,ha,e⟩ := Option.bind_eq_some_iff.mp h
    change p.par t b a = some i at e
    exact mem_image.mpr ⟨a,((p.state t).live_iff _ _).mpr ⟨r,ha⟩,by simp [e]⟩
  exact (card_le_card sub).trans card_image_le

theorem fewer (t b) : p.count t b ≤ p.count 0 b := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (p.no_increase t b).trans ih

theorem still {t b} (h : b ≠ direction t) (a) :
    (p.state (t+1)).inc b a = (p.state t).inc b a := by
  ext r
  simp only [State.inc,state,advance,step,if_neg h]
  cases (p.state t).own b r <;> simp

theorem growth {t m} (ht : t < p.H) (a)
    (small : ∀ i, ((p.state t).inc (direction t) i).card ≤ m) :
    ((p.state (t+1)).inc (direction t) a).card ≤ m * draws (t/2) := by
  classical
  let b := direction t
  let kids := (p.N t).active.filter fun i =>
    (p.N t).parent (p.draw t) (draws (t/2)) i = some a
  have sub : (p.state (t+1)).inc b a ⊆ kids.biUnion ((p.state t).inc b) := by
    intro r hr
    have hr' : p.forest.owner (t+1) b r = some a := (mem_filter.mp hr).2
    rw [p.forest.evolve] at hr'
    obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp hr'
    have mem : i ∈ (p.N t).active := ((p.state t).live_iff _ _).mpr ⟨r,hi⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem,(p.rule ht i mem).symm.trans h⟩,
      mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_card_nsmul _ _ m (fun i _ => small i)).trans
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((p.N t).arity _ (NeZero.pos _))

def cap (t : ℕ) := p.D * ∏ j ∈ range t, draws j

theorem per_round (t : ℕ) (ht : 2*t ≤ p.H) (b a) :
    ((p.state (2*t)).inc b a).card ≤ p.cap t := by
  induction t generalizing b a with
  | zero =>
    simpa [State.inc,state,cap] using degree (p.endpoint b) rank p.inj p.pos a
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega,cap,prod_range_succ,← mul_assoc]
    have left : direction (2*t) = false := by simp [direction]
    have right : direction (2*t+1) = true := by simp [direction,Nat.add_mod]
    cases b
    · rw [p.still (by simp [right])]
      simpa only [left,Nat.mul_div_cancel_left _ (by decide : 0<2),cap] using
        p.growth (t := 2*t) (by omega) a (ih (by omega) _)
    · have z := p.growth (t := 2*t+1) (m := p.cap t) (by omega) a (by
        intro i;rw [right,p.still (by simp [left])]; exact ih (by omega) _ _)
      rw [right,show (2*t+1)/2 = t by omega] at z
      exact z
end Run
end
end Dag.Compression.Build
