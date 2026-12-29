import Dag.HeapLedger

/-! Finite binary heap exploration. Ranks describe true keys and are
used only to specify the priority queue and the answer. -/
namespace Dag.Heap
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

structure Binary (V : Type*) [Fintype V] where
  root : V
  child : V → Finset V
  two : ∀ x, (child x).card ≤ 2
  rank : V → ℕ
  strict : Function.Injective rank
  above : ∀ x, x ≠ root → ∃ y, x ∈ child y ∧ rank y < rank x
  parent : ∀ x y z, x ∈ child y → x ∈ child z → y = z
  order : ∀ x y, x ∈ child y → rank y < rank x

structure Frame (B : Binary V) where
  seen : Finset V
  opened : Finset V
  taken : Finset V
  marked : Finset V
  rep : V → ℕ
  root : B.root ∈ seen
  started : opened ⊆ seen
  removed : taken ⊆ seen
  closed : ∀ x ∈ opened, B.child x ⊆ seen
  pushed : opened ⊆ taken ∪ marked
  ledger : Ledger seen marked
  upper : ∀ x ∈ seen \ taken, B.rank x ≤ rep x
  exactKey : ∀ x ∈ seen \ taken, x ∉ marked → rep x = B.rank x

variable {B : Binary V}
namespace Frame
variable (s : Frame B)

def pending := (s.taken ∪ s.marked) \ s.opened
def queue := s.seen \ s.taken

theorem frontier (done : s.pending = ∅) {x} (hx : x ∉ s.seen) :
    ∃ y ∈ s.queue, y ∉ s.marked ∧ B.rank y < B.rank x := by
  induction x using WellFounded.induction (measure B.rank).wf with
  | h x ih =>
    obtain ⟨y,child,lt⟩ := B.above x (by rintro rfl; exact hx s.root)
    by_cases hy : y ∈ s.seen
    · have no : y ∉ s.taken ∪ s.marked := fun h =>
        hx (s.closed y (sdiff_eq_empty_iff_subset.mp done h) child)
      rw [mem_union,not_or] at no
      exact ⟨y,mem_sdiff.mpr ⟨hy,no.1⟩,no.2,lt⟩
    obtain ⟨z,hz,hf,h⟩ := ih y lt hy
    exact ⟨_,hz,hf,h.trans lt⟩

theorem ready (done : s.pending = ∅) (lt : s.taken.card < Fintype.card V) :
    s.queue.Nonempty := by
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show s.taken.card < (univ : Finset V).card by simpa)
  by_cases e : x ∈ s.seen
  · exact ⟨x,mem_sdiff.mpr ⟨e,hx⟩⟩
  obtain ⟨y,hy,_⟩ := s.frontier done e
  exact ⟨_,hy⟩

theorem pop_before (done : s.pending = ∅) {p} (hp : p ∈ s.queue)
    (best : ∀ i ∈ s.queue, s.rep p ≤ s.rep i) {x} (unseen : x ∉ s.seen) :
    B.rank p < B.rank x := by
  obtain ⟨y,hy,hf,lt⟩ := s.frontier done unseen
  exact (s.upper p hp).trans_lt ((best y hy).trans_lt (by rw [s.exactKey y hy hf];exact lt))

structure Valid (s : Frame B) : Prop where
  growth : s.seen.card ≤ 1+2*s.opened.card
  early : ∀ x ∉ s.seen, ∀ y ∈ s.taken, B.rank y < B.rank x

theorem budget (v : s.Valid) : 7*s.seen.card ≤ 8*(1+2*s.taken.card) :=
  (expansion s.ledger s.pushed v.growth).2

inductive Step (s u : Frame B) : Prop
  | expand (x) (hx : x ∈ s.pending) (add : u.seen = s.seen ∪ B.child x)
      (push : u.opened = insert x s.opened) (same : u.taken = s.taken)
  | pop (x) (done : s.pending = ∅) (hx : x ∈ s.queue)
      (best : ∀ i ∈ s.queue, s.rep x ≤ s.rep i) (same : u.seen = s.seen)
      (opens : u.opened = s.opened) (take : u.taken = insert x s.taken)

def ticks := s.opened.card + s.taken.card

theorem preserve {u : Frame B} (v : s.Valid) (h : s.Step u) :
    u.Valid ∧ u.ticks = s.ticks + 1 ∧ u.taken.card ≤ s.taken.card+1 := by
  cases h with
  | expand x hx add push same =>
    have hsize : u.opened.card = s.opened.card + 1 := by
      rw [push,card_insert_of_notMem (mem_sdiff.mp hx).2]
    refine ⟨⟨?_,?_⟩,?_,by rw [same];omega⟩
    · rw [add,hsize]
      have := card_union_le s.seen (B.child x)
      have := B.two x
      have := v.growth
      omega
    · rw [add,same]
      exact fun a ha => v.early a (fun e => ha (mem_union_left _ e))
    · unfold ticks; rw [hsize,same];omega
  | pop x done hx best same opens take =>
    have size : u.taken.card = s.taken.card+1 := by
      rw [take,card_insert_of_notMem (mem_sdiff.mp hx).2]
    refine ⟨⟨by rw [same,opens];exact v.growth,?_⟩,?_,size.le⟩
    · rw [same,take]
      intro a ha y hy
      rcases mem_insert.mp hy with rfl | hi
      · exact s.pop_before done hx best ha
      · exact v.early a ha y hi
    · unfold ticks;rw [opens,size];omega
end Frame

/-- The transition functions include the queue memory in the abstract
state Q. Only the frame is used for specification and termination. -/
structure Driver (B : Binary V) (Q : Type*) where
  start : Q
  view : Q → Frame B
  root : (view start).seen = {B.root}
  empty : (view start).taken = ∅
  open0 : (view start).opened = ∅
  step : Q → Q
  law : ∀ q, (view q).taken.card < Fintype.card V → (view q).Step (view (step q))

namespace Driver
variable {Q : Type*} (M : Driver B Q)

def loop (k : ℕ) : ℕ → Q → Q
  | 0, q => q
  | fuel+1, q => if (M.view q).taken.card < k then loop k fuel (M.step q) else q

def finish (k : ℕ) := M.view (M.loop k (5*k) M.start)

theorem termination {k fuel : ℕ} (kp : 0 < k) (kn : k ≤ Fintype.card V) (q : Q)
    (v : (M.view q).Valid) (size : (M.view q).taken.card ≤ k)
    (enough : 5*k ≤ (M.view q).ticks + fuel) :
    (M.view (M.loop k fuel q)).Valid ∧ (M.view (M.loop k fuel q)).taken.card = k := by
  induction fuel generalizing q with
  | zero =>
    have budget := (M.view q).budget v
    have sub := card_le_card (M.view q).started
    unfold Frame.ticks at enough
    exact ⟨v,by rw [loop];omega⟩
  | succ f ih =>
    rw [loop]
    split
    · rename_i lt
      obtain ⟨h,e,u⟩ := (M.view q).preserve v (M.law q (lt.trans_le kn))
      exact ih _ h (by omega) (by omega)
    · exact ⟨v,by omega⟩

theorem explore {k} (kp : 0 < k) (kn : k ≤ Fintype.card V) :
    (M.finish k).Valid ∧ (M.finish k).taken.card = k ∧
      7*(M.finish k).seen.card ≤ 8*(1+2*k) ∧ (M.finish k).ticks ≤ 5*k := by
  have init : (M.view M.start).Valid := by
    constructor
    · simp [M.root,M.open0]
    · simp [M.empty]
  obtain ⟨v,eq⟩ := M.termination (fuel := 5*k) kp kn M.start init (by simp [M.empty]) (by omega)
  have sz := (M.finish k).budget v
  change (M.finish k).taken.card = k at eq
  have sub := card_le_card (M.finish k).started
  exact ⟨v,eq,by omega,by unfold Frame.ticks;omega⟩
end Driver
end Dag.Heap
