import Dag.Process

/-! Appendix A. Totalize the two parent maps. A positive first component
is the step of retirement plus one. Retired roots keep their own identity. -/
namespace Dag.Compression.Merges
open Finset
noncomputable section
variable {V R : Type*} {rank : V → ℕ} {ps : List (V × V)}
abbrev Tag := ℕ × ℕ
abbrev PairId := Tag × Tag

def active (a : Tag) : Option ℕ := if a.1 = 0 then some a.2 else none
variable (F : Merges R rank ps)
def up (t : ℕ) (b : Bool) (a : Tag) : Tag :=
  if a.1 = 0 then
    match F.parent t b a.2 with
    | some i => (0,i)
    | none => (t+1,a.2)
  else a

def ancestor (b : Bool) (r : R) : ℕ → Tag
  | 0 => (0,(F.owner 0 b r).getD 0)
  | t+1 => F.up t b (ancestor b r t)

def pairAt (t : ℕ) (r : R) : PairId := (F.ancestor false r t,F.ancestor true r t)
def ascend (t : ℕ) (a : PairId) : PairId := (F.up t false a.1,F.up t true a.2)

theorem project (r : R) (b : Bool) (t : ℕ) : active (F.ancestor b r t) = F.owner t b r := by
  induction t with
  | zero =>
    obtain ⟨a,ha,_⟩ := F.initial r b
    simp [ancestor,ha,active]
  | succ t ih =>
    rw [ancestor,F.evolve,← ih]
    unfold up
    split
    · rename_i eq
      cases hp : F.parent t b (F.ancestor b r t).2 <;> simp [active,eq,hp]
    · rename_i ne
      simp [active,ne]

theorem age (r : R) (b : Bool) (t : ℕ) : (F.ancestor b r t).1 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [ancestor,up]; split
    · split <;> simp
    · exact ih.trans (Nat.le_succ t)

theorem unchanged {b t} (h : b ≠ direction t) (a) : F.up t b a = a := by
  unfold up
  split
  · rename_i e
    rw [(F.fixed t b _ h).1]; exact Prod.ext e.symm rfl
  · rfl

theorem nextPair (t) (r : R) : F.pairAt (t+1) r = F.ascend t (F.pairAt t r) := by simp only [pairAt,ancestor,ascend]
theorem forward {r s : R} {t u} (le : t ≤ u) (h : F.pairAt t r = F.pairAt t s) :
    F.pairAt u r = F.pairAt u s := by
  induction le with
  | refl => exact h
  | step _ ih => rw [F.nextPair,F.nextPair,ih]

theorem projected {r s : R} {t} (eq : F.pairAt t r = F.pairAt t s) : F.node t r = F.node t s := by
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  simp only [node,← F.project,e,f]

theorem valid_eq {r s : R} {t} (eq : F.pairAt t r = F.pairAt t s) :
    F.valid t r ↔ F.valid t s := by simp only [valid,F.projected eq]

theorem from_live {r s : R} {t} (v : F.valid t r) (e : F.node t r = F.node t s) :
    F.pairAt t r = F.pairAt t s := by
  obtain ⟨a,b,h,_⟩ := v
  have recover (j : ℕ) (x : Tag) (u : active x = some j) : x = (0,j) := by
    unfold active at u
    split at u
    · exact Prod.ext (by assumption) (Option.some.inj u)
    · contradiction
  have same (r : R) (eq : F.node t r = (some a,some b)) : F.pairAt t r = ((0,a),(0,b)) := by
    simp only [node,← F.project] at eq
    exact Prod.ext (recover _ _ (Prod.mk.inj eq).1) (recover _ _ (Prod.mk.inj eq).2)
  exact (same _ h).trans (same _ (e.symm.trans h)).symm

variable [Fintype R]
def occurring (t : ℕ) (b : Bool) := univ.image fun r => F.ancestor b r t
def kids (t : ℕ) (p : Tag) :=
  (F.occurring t (direction t)).filter fun a => F.up t (direction t) a = p

theorem retired_unary {t p} (ret : p.1 ≠ 0) (a : Tag) (ha : a ∈ F.kids t p) : a.2 = p.2 := by
  have e := (mem_filter.mp ha).2
  unfold up at e
  split at e
  · split at e
    · exact (ret (congrArg Prod.fst e.symm)).elim
    · exact (Prod.mk.inj e).2
  · exact congrArg Prod.snd e

theorem retired_single {t : ℕ} {p : Tag} (ret : p.1 ≠ 0) : (F.kids t p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have spec (x) (hx : x ∈ F.kids t p) : x.1 = if t < p.1 then 0 else p.1 := by
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp mem
    unfold up at eq
    split at eq
    · rename_i live
      split at eq
      · exact (ret (congrArg Prod.fst eq.symm)).elim
      · have e : t+1 = p.1 := congrArg Prod.fst eq
        rw [if_pos (by omega)];exact live
    · have e := F.age r (direction t) t
      rw [eq] at e ⊢
      rw [if_neg (by omega)]
  exact Prod.ext ((spec a ha).trans (spec b hb).symm)
    ((F.retired_unary ret a ha).trans (F.retired_unary ret b hb).symm)

theorem arity_of_blocks {t B : ℕ} (N : Neighbours) (draw : ℕ → Bool)
    (hb : 0 < B) (has : ∀ r i, F.owner t (direction t) r = some i → i ∈ N.active)
    (step : ∀ i ∈ N.active, F.parent t (direction t) i = N.parent draw B i) (p : Tag) :
    (F.kids t p).card ≤ B := by
  by_cases h : p.1 = 0
  · have data (x) (hx : x ∈ F.kids t p) :
        x.1 = 0 ∧ x.2 ∈ N.active ∧ N.parent draw B x.2 = some p.2 := by
      obtain ⟨mem,e⟩ := mem_filter.mp hx
      obtain ⟨r,_,hr⟩ := mem_image.mp mem
      unfold up at e
      split at e
      · rename_i alive
        have mem := has r x.2 (by rw [← F.project,hr];simp [active,alive])
        refine ⟨alive,mem,?_⟩
        rw [← step _ mem]
        split at e
        · rename_i eq
          exact eq.trans (congrArg some (congrArg Prod.snd e))
        · have : t+1 = p.1 := congrArg Prod.fst e
          omega
      · subst p; contradiction
    apply le_trans _ (N.arity draw (p := p.2) hb)
    exact card_le_card_of_injOn Prod.snd (fun _ ha => mem_filter.mpr (data _ ha).2)
      (fun _ ha _ hb e => Prod.ext ((data _ ha).1.trans (data _ hb).1.symm) e)
  exact (F.retired_single h).trans hb
end
end Dag.Compression.Merges
