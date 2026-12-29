import Dag.Neighbours

/-! Generate the two forests, recording one emission for each
strictly changing child. No deduplication of the emission log. -/
namespace Dag.Compression.Build
open Finset
noncomputable section
structure Run (R : Type*) {V : Type*} (rank : V → ℕ) where
  input : R → V × V
  inj : Function.Injective rank
  strict : ∀ r, rank (input r).1 < rank (input r).2
  D : ℕ
  pos : 0 < D
  H : ℕ
  draw : ℕ → ℕ → Bool

namespace Run
variable {V R : Type*} {rank : V → ℕ} (p : Run R rank) [Fintype R]
def endpoint (b : Bool) (r : R) := if b then (p.input r).2 else (p.input r).1

def step (t : ℕ) (s : State V R) (b : Bool) (i : ℕ) :=
  if b = direction t then
    if t < p.H ∧ i ∈ s.live b then
      (s.lists rank b).parent (p.draw t) (draws (t/2)) i
    else none
  else some i

def advance (t : ℕ) (s : State V R) : State V R where
  own b r := (s.own b r).bind (p.step t s b)
  key b i := if b = direction t then s.key (!b) (Nat.unpair i).1 else s.key b i

variable [DecidableEq V] [Nonempty V]
def state : ℕ → State V R
  | 0 => ⟨fun b r => some (leaf (p.endpoint b) rank p.D r),
    fun _ i => Function.invFun rank (Nat.unpair i).1⟩
  | t+1 => p.advance t (state t)

def par (t : ℕ) := p.step t (p.state t)
def N (t : ℕ) := (p.state t).lists rank (direction t)

theorem paired {t b i j} (dir : b = direction t) (h : p.par t b i = some j) :
    t < p.H ∧ i ∈ (p.state t).live b ∧
    prefer b (rank ((p.state t).key b i)) (rank ((p.state (t+1)).key b j)) := by
  classical
  rw [par,step,if_pos dir] at h
  split at h
  · rename_i ok
    refine ⟨ok.1,ok.2,?_⟩
    obtain ⟨x,_,hg,e,_⟩ := ((p.state t).lists rank b).valid_parent (p.draw t)
      (NeZero.pos _) ok.2 h
    have hx := (p.state t).candidate rank b (p.draw t) (mem_filter.mp hg).2
    rw [state,advance,e]
    simp only [if_pos dir,Nat.unpair_pair]
    exact (mem_filter.mp hx).2.2
  · contradiction

def report (t i : ℕ) :=
  let b := direction t
  (p.par t b i).bind fun j =>
    let x := (p.state t).key b i
    let y := (p.state (t+1)).key b j
    if x = y then none else some (if b then (y,x) else (x,y))

def links (t) := (p.N t).active.toList.filterMap (p.report t)
def log := (List.range p.H).flatMap p.links

theorem log_strict {x y} (h : (x,y) ∈ p.log) : rank x < rank y := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp ht
  obtain ⟨j,hj,eq⟩ := Option.bind_eq_some_iff.mp e
  have z := (p.paired rfl hj).2.2
  dsimp only at eq
  split at eq
  · contradiction
  · rename_i ne
    have neq := p.inj.ne ne
    cases dir : direction t <;>
      simp only [dir,prefer,Bool.false_eq_true,↓reduceIte,Option.some.injEq,
        Prod.mk.injEq] at eq z neq <;> obtain ⟨rfl,rfl⟩ := eq <;> omega

def forest : Merges R rank p.log where
  input := p.input
  owner t := (p.state t).own
  key t := (p.state t).key
  parent := p.par
  initial := by
    intro r b
    refine ⟨leaf (p.endpoint b) rank p.D r,rfl,?_⟩
    simp only [state,leaf,Nat.unpair_pair,Function.leftInverse_invFun p.inj _]
    rfl
  increasing := p.strict
  evolve t b r := by rw [state];rfl
  fixed t b i ne := by simp [par,step,state,advance,ne]
  emitted := by
    rintro t _ i j rfl h
    obtain ⟨ht,hi,_⟩ := p.paired rfl h
    by_cases e : (p.state t).key (direction t) i = (p.state (t+1)).key (direction t) j
    · exact .inl e
    exact .inr (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_filterMap.mpr
      ⟨i,mem_toList.mpr hi,by simp [report,h,e]⟩⟩)
  strict _ _ := p.log_strict
end Run
end
end Dag.Compression.Build
