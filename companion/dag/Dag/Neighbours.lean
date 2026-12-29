import Dag.Leaves

/-! Adjacency is computed from record incidence. The tiebreaker is
cluster identity on both sides, including for equal representatives. -/
namespace Dag.Compression.Build
open Finset
noncomputable section
variable {V R : Type*} [Fintype R]

structure State (V R : Type*) where
  own : Bool → R → Option ℕ
  key : Bool → ℕ → V

def before (b : Bool) (f : ℕ → ℕ) (i j : ℕ) :=
  (if b then f j < f i else f i < f j) ∨ (f i = f j ∧ i ≤ j)

theorem ordering (s : Finset ℕ) (b : Bool) (f : ℕ → ℕ) :
    ∃ l : List ℕ, l.Nodup ∧ l.toFinset = s ∧ l.Pairwise (before b f) := by
  classical
  letI : IsTrans ℕ (before b f) := ⟨by unfold before;cases b <;> simp <;> intros <;> omega⟩
  letI : IsAntisymm ℕ (before b f) := ⟨by unfold before;cases b <;> simp <;> intros <;> omega⟩
  letI : IsTotal ℕ (before b f) := ⟨by unfold before;cases b <;> simp <;> intros <;> omega⟩
  exact ⟨_,sort_nodup _ s,sort_toFinset _ _,sort_sorted _ _⟩

namespace State
variable (s : State V R) (rank : V → ℕ) (b : Bool)
open scoped Classical
def live := univ.biUnion fun r => (s.own b r).toFinset
theorem live_iff (a : ℕ) : a ∈ s.live b ↔ ∃ r, s.own b r = some a := by simp [live]

def adj (a : ℕ) := (s.live (!b)).filter fun x =>
  (∃ r, s.own b r = some a ∧ s.own (!b) r = some x) ∧
    prefer b (rank (s.key b a)) (rank (s.key (!b) x))

def order (a : ℕ) := ordering (s.adj rank b a) b (rank ∘ s.key (!b))
def seq (a : ℕ) := (s.order rank b a).choose
def atIndex (a i : ℕ) := if h : i < (s.seq rank b a).length then (s.seq rank b a)[i] else 0

def lists : Neighbours where
  active := s.live b
  degree a := (s.seq rank b a).length
  nbr := s.atIndex rank b
  unique := by
    intro a _ i hi j hj e
    rw [atIndex,dif_pos (mem_range.mp hi),atIndex,dif_pos (mem_range.mp hj)] at e
    exact ((s.order rank b a).choose_spec.1.getElem_inj_iff).mp e

theorem in_list (a x : ℕ) : x ∈ s.adj rank b a ↔
    ∃ i < (s.lists rank b).degree a, (s.lists rank b).nbr a i = x := by
  have e : (s.seq rank b a).toFinset = _ := (s.order rank b a).choose_spec.2.1
  rw [← e,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
    exact ⟨i,hi,by change s.atIndex rank b a i = x; rwa [atIndex,dif_pos hi]⟩
  · rintro ⟨i,hi,rfl⟩
    change s.atIndex rank b a i ∈ _
    change i < (s.seq rank b a).length at hi
    rw [atIndex,dif_pos hi]
    exact List.getElem_mem _

theorem sorted (a i j) (le : i ≤ j) (lt : j < (s.lists rank b).degree a) :
    prefer b (rank (s.key (!b) ((s.lists rank b).nbr a i)))
      (rank (s.key (!b) ((s.lists rank b).nbr a j))) := by
  rcases le.eq_or_lt with rfl | ij
  · simp [prefer]
  have h := List.pairwise_iff_getElem.mp (s.order rank b a).choose_spec.2.2 i j
    (ij.trans lt) lt ij
  change j < (s.seq rank b a).length at lt
  simp only [lists,atIndex,dif_pos lt,dif_pos (ij.trans lt)]
  unfold before at h
  cases b <;> simp only [Function.comp_apply,prefer,Bool.false_eq_true,↓reduceIte,seq] at * <;> omega

theorem candidate (draw : ℕ → Bool) {a x} (h : (s.lists rank b).first draw a = some x) :
    x ∈ s.adj rank b a := by
  unfold Neighbours.first at h
  split at h
  · rename_i hx
    exact (s.in_list rank b a x).mpr ⟨_,mem_range.mp
      (mem_filter.mp (min'_mem _ hx)).1,Option.some.inj h⟩
  · contradiction
end State
end
end Dag.Compression.Build
