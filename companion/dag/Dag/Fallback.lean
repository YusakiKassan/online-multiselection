import Dag.Online
import Dag.Compression

/-! Comparison-only preprocessing for the sorting fallback. -/
namespace Dag
variable {V : Type*} [DecidableEq V]

/-- Execution trace. Each request is made after putting the preceding answer
in the public history. There is no input containing future sizes. -/
def interact (ask : Request V) (history : List (Finset V)) (rem : List V) :
    List (ℕ × Finset V) :=
  if h : 0 < rem.length then
    let b := ask history rem.length h
    let answer := (rem.take b.val).toFinset
    (b.val, answer) :: interact ask (history ++ [answer]) (rem.drop b.val)
  else []
termination_by rem.length
decreasing_by
  rw [List.length_drop]
  have := (ask history rem.length h).property.1
  omega

theorem interact_spec (ask : Request V) (history : List (Finset V)) (rem : List V) :
    (interact ask history rem).map Prod.fst = requests ask history rem ∧
    (interact ask history rem).map Prod.snd = cut (requests ask history rem) rem := by
  induction history, rem using requests.induct ask with
  | case1 hist rem h b ih =>
    rw [interact, requests, dif_pos h, dif_pos h]
    exact ⟨congrArg (List.cons _) ih.1, congrArg (List.cons _) ih.2⟩
  | case2 hist rem h =>
    rw [interact, requests, dif_neg h, dif_neg h]
    exact ⟨rfl, rfl⟩

def sortAndServe (input : List V) (cmp : V → V → Bool) (ask : Request V) :=
  interact ask [] (input.mergeSort cmp)

variable [Fintype V] {input xs : List V} {E : Graph V} {cmp : V → V → Bool}

theorem sort_true (h : Extension E xs) (hp : input.Perm xs)
    (hc : ∀ x y, cmp x y = true ↔ xs.idxOf x ≤ xs.idxOf y) :
    input.mergeSort cmp = xs := by
  have tr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true :=
    fun a b c x y => (hc a c).mpr (le_trans ((hc _ _).mp x) ((hc _ _).mp y))
  have tot : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hc, hc]
    exact le_total _ _
  apply List.Perm.eq_of_sorted _ (List.sorted_mergeSort tr tot input)
    (h.ranked.imp (fun {a b} hlt => (hc a b).mpr hlt.le))
    ((List.mergeSort_perm _ _).trans hp)
  intro a b _ _ hab hba
  have he := le_antisymm ((hc a b).mp hab) ((hc b a).mp hba)
  have ha := List.idxOf_lt_length_iff.mpr (h.mem a)
  have hb := List.idxOf_lt_length_iff.mpr (h.mem b)
  have eq : xs[xs.idxOf a] = xs[xs.idxOf b] := by simp only [he]
  simpa only [List.getElem_idxOf ha, List.getElem_idxOf hb] using eq

theorem sort_and_serve_correct (h : Extension E xs) (hp : input.Perm xs)
    (hc : ∀ x y, cmp x y = true ↔ xs.idxOf x ≤ xs.idxOf y) (ask : Request V) :
    let trace := sortAndServe input cmp ask
    Composition (Fintype.card V) (trace.map Prod.fst) ∧
    Exact (fun x => xs.idxOf x) Finset.univ (trace.map Prod.fst) (trace.map Prod.snd) ∧
    trace.map Prod.snd ∈ tables E (trace.map Prod.fst) := by
  unfold sortAndServe
  rw [sort_true h hp hc]
  dsimp only
  rw [(interact_spec ask [] xs).1, (interact_spec ask [] xs).2]
  exact adaptive_correct h ask

theorem sort_chain_correct {es : List (V × V)} (h : Extension (Compression.records es) xs)
    (hp : input.Perm xs) (hc : ∀ x y, cmp x y = true ↔ xs.idxOf x ≤ xs.idxOf y) :
    Compression.Correct (Compression.records es) xs
      (Compression.select (input.mergeSort cmp) es none) := by
  rw [sort_true h hp hc]
  exact Compression.fallback_correct h

end Dag
