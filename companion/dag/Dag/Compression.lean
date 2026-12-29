import Dag.Model

/-! Theorem 9. Comparison edges and a total sorted-chain fallback. -/
namespace Dag.Compression
open Relation Finset
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (V × V)
def edge (s : Edges V) : Graph V := fun x y => (x,y) ∈ s
def records (es : List (V × V)) : Graph V := fun x y => (x,y) ∈ es
def Increasing (r : V → ℕ) (s : Edges V) := ∀ x y, edge s x y → r x < r y
def Covers (E : Graph V) (s : Edges V) := ∀ x y, E x y → TransGen (edge s) x y

def chain : List V → Edges V
  | [] => ∅
  | [_] => ∅
  | x :: y :: zs => insert (x,y) (chain (y :: zs))

theorem chain_size (ys : List V) : (chain ys).card ≤ ys.length - 1 := by
  induction ys with
  | nil => simp [chain]
  | cons a ys ih =>
    cases ys with
    | nil => simp [chain]
    | cons b zs =>
      rw [chain]
      apply (card_insert_le _ _).trans
      simp only [List.length_cons] at ih ⊢
      omega

theorem chain_increasing {r : V → ℕ} {ys : List V}
    (h : ys.Pairwise fun x y => r x < r y) : Increasing r (chain ys) := by
  induction ys with
  | nil => simp [Increasing, edge, chain]
  | cons a ys ih =>
    cases ys with
    | nil => simp [Increasing, edge, chain]
    | cons b zs =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
      intro x y e
      rw [edge, chain, mem_insert] at e
      rcases e with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ha _ (by simp)
      · exact ih ht x y he

private theorem tail_chain (a : V) (ys : List V) : chain ys ⊆ chain (a :: ys) := by
  cases ys with
  | nil => simp [chain]
  | cons b zs => exact subset_insert (a,b) (chain (b :: zs))

private theorem chain_head (a : V) {y : V} {ys : List V} (hy : y ∈ ys) :
    TransGen (edge (chain (a :: ys))) a y := by
  induction ys generalizing a with
  | nil => simp at hy
  | cons b zs ih =>
    have e : edge (chain (a :: b :: zs)) a b := by simp [edge, chain]
    rcases List.mem_cons.mp hy with rfl | h
    · exact .single e
    · exact .head e (TransGen.mono (fun _ _ h => tail_chain a (b :: zs) h)
        (ih b h))

theorem chain_reach {r : V → ℕ} {ys : List V}
    (hs : ys.Pairwise fun x y => r x < r y)
    {x y : V} (hx : x ∈ ys) (hy : y ∈ ys) (hlt : r x < r y) :
    TransGen (edge (chain ys)) x y := by
  induction ys with
  | nil => simp at hx
  | cons a zs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact chain_head _ ((List.mem_cons.mp hy).resolve_left
        (fun eq => hlt.ne (congrArg r eq.symm)))
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact (hlt.not_ge (ha x hxt).le).elim
      · exact TransGen.mono (fun _ _ h => tail_chain a zs h) (ih ht hxt hyt)

variable {E : Graph V} {s : Edges V}

omit [DecidableEq V] in
theorem Covers.paths (h : Covers E s) {x y : V} (p : TransGen E x y) :
    TransGen (edge s) x y := by
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

variable [Fintype V] {xs : List V}

theorem Covers.M_le (h : Covers E s) (bs : List ℕ) :
    M (edge s) bs ≤ M E bs := by
  apply card_le_card
  intro t ht
  obtain ⟨ys, hy, he⟩ := mem_tables.mp ht
  exact mem_tables.mpr ⟨ys, ⟨hy.1, fun x y e => hy.path (h x y e)⟩, he⟩

structure Correct (E : Graph V) (xs : List V) (s : Edges V) : Prop where
  ordered : Extension (edge s) xs
  covered : Covers E s
  size : s.card ≤ 256 * Fintype.card V

theorem chain_correct (h : Extension E xs) : Correct E xs (chain xs) where
  ordered := ⟨h.1, chain_increasing h.ranked⟩
  covered := fun x y e => chain_reach h.ranked (h.mem x) (h.mem y) (h.2 x y e)
  size := (chain_size xs).trans (by rw [h.length]; omega)

/-- The three output cases. The attempt is the list before deduplication.
A missing or over-budget attempt takes the sorted fallback. -/
def select (xs : List V) (es : List (V × V)) (attempt : Option (List (V × V))) :
    Edges V :=
  if es.length ≤ 256 * Fintype.card V then es.toFinset
  else match attempt with
    | none => chain xs
    | some out => if out.length ≤ 256 * Fintype.card V then out.toFinset else chain xs

theorem select_correct {es : List (V × V)} (h : Extension (records es) xs)
    {attempt : Option (List (V × V))}
    (ha : ∀ out, attempt = some out →
      Increasing (fun x => xs.idxOf x) out.toFinset ∧ Covers (records es) out.toFinset) :
    Correct (records es) xs (select xs es attempt) := by
  unfold select
  split
  · exact ⟨⟨h.1, fun x y e => h.2 x y (List.mem_toFinset.mp e)⟩,
      fun _ _ e => .single (List.mem_toFinset.mpr e),
      (List.toFinset_card_le _).trans ‹_›⟩
  · cases attempt with
    | none => exact chain_correct h
    | some out =>
      simp only
      split
      · exact ⟨⟨h.1, (ha out rfl).1⟩, (ha out rfl).2,
          (List.toFinset_card_le _).trans ‹_›⟩
      · exact chain_correct h

theorem fallback_correct {es : List (V × V)} (h : Extension (records es) xs) :
    Correct (records es) xs (select xs es none) :=
  select_correct h (fun _ e => by cases e)

end Dag.Compression
