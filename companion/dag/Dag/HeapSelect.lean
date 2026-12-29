import Dag.HeapExplore

/-! A concrete deterministic specification of the return set, and
cost accounting for any driver with the refill ledger. -/
namespace Dag.Heap
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {B : Binary V}

def First (B : Binary V) (S : Finset V) (k : ℕ) (out : Finset V) :=
  out ⊆ S ∧ out.card = k ∧ ∀ i ∈ out, ∀ j ∈ S, j ∉ out → B.rank i < B.rank j

theorem first_exists (B : Binary V) (S : Finset V) {k : ℕ} (h : k ≤ S.card) :
    ∃ out, First B S k out := by
  induction k generalizing S with
  | zero => exact ⟨∅,by simp [First]⟩
  | succ k ih =>
    obtain ⟨x,hx,best⟩ := exists_min_image S B.rank (card_pos.mp (by omega))
    obtain ⟨out,sub,sz,lt⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx];omega)
    refine ⟨insert x out,insert_subset_iff.mpr ⟨hx,sub.trans (erase_subset _ _)⟩,
      by rw [card_insert_of_notMem (fun e => (mem_erase.mp (sub e)).1 rfl),sz],?_⟩
    intro i hi j hj hn
    rw [mem_insert,not_or] at hn
    rcases mem_insert.mp hi with rfl | h'
    · exact lt_of_le_of_ne (best j hj) (fun e => hn.1 (B.strict e.symm))
    exact lt _ h' _ (mem_erase.mpr ⟨hn.1,hj⟩) hn.2

theorem first_unique {A C S : Finset V} {k : ℕ} (h : First B S k A) (g : First B S k C) :
    A = C := by
  apply eq_of_subset_of_card_le _ (by rw [h.2.1,g.2.1])
  intro i hi
  by_contra e
  have sub : ¬ C ⊆ A := fun t => e (by rw [eq_of_subset_of_card_le t
    (show A.card ≤ C.card by rw [h.2.1,g.2.1])];exact hi)
  obtain ⟨j,hj,nj⟩ := not_subset.mp sub
  exact (h.2.2 i hi j (g.1 hj) nj).not_ge (g.2.2 j hj i (h.1 hi) e).le

def select (B : Binary V) (S : Finset V) (k : ℕ) :=
  if h : k ≤ S.card then (first_exists B S h).choose else S

namespace Driver
variable {Q : Type*} (M : Driver B Q)

theorem exact_selection {k} (kp : 0 < k) (kn : k ≤ Fintype.card V) :
    First B univ k (select B (M.finish k).seen k) := by
  obtain ⟨v,eq,_⟩ := M.explore kp kn
  let s := M.finish k
  have size : k ≤ s.seen.card := eq.symm.le.trans (card_le_card s.removed)
  rw [select,dif_pos size]
  let A := (first_exists B s.seen size).choose
  obtain ⟨sub,sz,better⟩ := (first_exists B s.seen size).choose_spec
  refine ⟨subset_univ _,sz,?_⟩
  intro i hi j _ hj
  by_cases h : j ∈ s.seen
  · exact better i hi j h hj
  by_cases taken : i ∈ s.taken
  · exact v.early j h i taken
  have missing : ¬ s.taken ⊆ A := by
    intro e
    have he : s.taken = A := eq_of_subset_of_card_le e (sz.le.trans eq.ge)
    exact taken (he.symm ▸ (show i ∈ A from hi))
  obtain ⟨p,hp,hn⟩ := not_subset.mp missing
  exact (better i hi p (s.removed hp) hn).trans (v.early j h p hp)

/-- Charge two accesses per opened item, one unit per driver step,
all weighted queue events and a linear final selection unit c per item. -/
theorem linear {k} (kp : 0 < k) (kn : k ≤ Fintype.card V)
    (refills : (M.finish k).ledger.Refills) (c : ℕ) :
    let s := M.finish k
    First B univ k (select B s.seen k) ∧ s.seen.card ≤ 4*k ∧
    2*s.opened.card + s.ticks + refills.cost + c*s.seen.card ≤ (2061+4*c)*k := by
  obtain ⟨_,_,budget,ticks⟩ := M.explore kp kn
  have bound : (M.finish k).seen.card ≤ 4*k := by omega
  have sub := card_le_card (M.finish k).started
  refine ⟨M.exact_selection kp kn,bound,?_⟩
  dsimp only
  linarith [refills.linear,Nat.mul_le_mul_left c bound]
end Driver

/-- An exact queue is a concrete instance of the transition interface.
It also witnesses non-vacuity without assuming a running time for argmin. -/
def clean (B : Binary V) (S O D : Finset V) (root : B.root ∈ S)
    (sub : O ⊆ S) (taken : D ⊆ S) (children : ∀ x ∈ O, B.child x ⊆ S)
    (pushed : O ⊆ D) : Frame B where
  seen := S
  opened := O
  taken := D
  marked := ∅
  rep := B.rank
  root := root
  started := sub
  removed := taken
  closed := children
  pushed := by simpa
  ledger := {
    H := 0
    nodes := fun _ => ∅
    history := fun _ _ => ∅
    lists := fun _ _ => ∅
    created := by simp
    unique := by simp
    used := by simp
    bags := by simp
    high := by simp }
  upper := fun _ _ => le_rfl
  exactKey := fun _ _ _ => rfl

abbrev Exact (B : Binary V) := {s : Frame B // s.marked = ∅}

theorem advance (q : Exact B) (lt : q.val.taken.card < Fintype.card V) :
    ∃ z : Exact B, q.val.Step z.val := by
  obtain ⟨s,he⟩ := q
  dsimp only at *
  have sub : s.opened ⊆ s.taken := by simpa [he] using s.pushed
  rcases s.pending.eq_empty_or_nonempty with e | h
  · obtain ⟨x,hx,best⟩ := exists_min_image s.queue s.rep (s.ready e lt)
    refine ⟨⟨clean B s.seen s.opened (insert x s.taken) s.root s.started
      (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,s.removed⟩) s.closed
      (sub.trans (subset_insert _ _)),rfl⟩,.pop x e hx best rfl rfl rfl⟩
  · obtain ⟨x,hx⟩ := h
    have tx : x ∈ s.taken := by simpa [he] using (mem_sdiff.mp hx).1
    let S := s.seen ∪ B.child x
    have hs : s.seen ⊆ S := subset_union_left
    have closed : ∀ i ∈ insert x s.opened, B.child i ⊆ S := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h'
      · exact subset_union_right
      · exact (s.closed _ h').trans hs
    refine ⟨⟨clean B S (insert x s.opened) s.taken (hs s.root)
      (insert_subset_iff.mpr ⟨hs (s.removed tx),s.started.trans hs⟩)
      (s.removed.trans hs) closed (insert_subset_iff.mpr ⟨tx,sub⟩),rfl⟩,
      .expand x hx rfl rfl rfl⟩

def exactDriver (B : Binary V) : Driver B (Exact B) where
  start := ⟨clean B {B.root} ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp),rfl⟩
  view := Subtype.val
  root := rfl
  empty := rfl
  open0 := rfl
  step q := if h : q.val.taken.card < Fintype.card V then (advance q h).choose else q
  law := by intro q h; rw [dif_pos h]; exact (advance q h).choose_spec
end
end Dag.Heap
