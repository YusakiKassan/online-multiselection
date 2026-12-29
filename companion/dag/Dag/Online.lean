import Dag.Model

/-! Exact prefix semantics for a fixed order and an adaptive requester. -/
namespace Dag

variable {V : Type*} [DecidableEq V]

theorem cut_append (bs cs : List ℕ) (xs : List V) :
    cut (bs ++ cs) xs = cut bs xs ++ cut cs (xs.drop bs.sum) := by
  induction bs generalizing xs with
  | nil => simp [cut]
  | cons b bs ih => simp [cut, ih, List.drop_drop]

/-- The specification uses sets only. Every returned key is smaller than
every key left over, and the last remaining set is empty. -/
inductive Exact (rank : V → ℕ) :
    Finset V → List ℕ → List (Finset V) → Prop
  | done : Exact rank ∅ [] []
  | step {s t u : Finset V} {b : ℕ} {bs : List ℕ} {out : List (Finset V)}
      (size : t.card = b) (positive : 0 < b)
      (partition : t ∪ u = s) (separate : Disjoint t u)
      (small : ∀ x ∈ t, ∀ y ∈ u, rank x < rank y)
      (rest : Exact rank u bs out) :
      Exact rank s (b :: bs) (t :: out)

theorem cut_exact {rank : V → ℕ} {xs : List V} {bs : List ℕ}
    (hn : xs.Nodup) (hr : xs.Pairwise fun x y => rank x < rank y)
    (hb : Composition xs.length bs) :
    Exact rank xs.toFinset bs (cut bs xs) := by
  induction bs generalizing xs with
  | nil =>
    have h : xs = [] := List.length_eq_zero_iff.mp hb.2.symm
    subst xs
    simpa [cut] using (Exact.done (rank := rank))
  | cons b bs ih =>
    have hsum : b + bs.sum = xs.length := hb.2
    have hle : b ≤ xs.length := by omega
    have part : xs.take b ++ xs.drop b = xs := List.take_append_drop _ _
    have hs : (xs.take b ++ xs.drop b).Pairwise (fun x y => rank x < rank y) :=
      part.symm ▸ hr
    obtain ⟨_, hs', hall⟩ := List.pairwise_append.mp hs
    have nt : (xs.take b).Nodup := List.Pairwise.take hn
    have nd : (xs.drop b).Nodup := List.Pairwise.drop hn
    apply Exact.step (u := (xs.drop b).toFinset)
    · rw [List.toFinset_card_of_nodup nt, List.length_take, min_eq_left hle]
    · exact hb.1 b (by simp)
    · rw [← List.toFinset_append, part]
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact lt_irrefl _ (hall x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy))
    · simpa only [List.mem_toFinset] using hall
    · apply ih nd hs'
      refine ⟨fun a ha => hb.1 a (List.mem_cons_of_mem _ ha), ?_⟩
      rw [List.length_drop]
      omega

variable [Fintype V] {E : Graph V} {xs : List V}

theorem online_correct (h : Extension E xs) {bs : List ℕ}
    (hb : Composition (Fintype.card V) bs) :
    Exact (fun x => xs.idxOf x) Finset.univ bs (cut bs xs) ∧
    cut bs xs ∈ tables E bs := by
  have full : xs.toFinset = Finset.univ := by ext; simp [h.mem]
  exact ⟨full ▸ cut_exact h.nodup h.ranked (h.length.symm ▸ hb),
    mem_tables.mpr ⟨xs, h, rfl⟩⟩

/-- The tape, if any, is fixed in the choice of requester. -/
abbrev Request (V : Type*) :=
  List (Finset V) → (n : ℕ) → 0 < n → {b : ℕ // 0 < b ∧ b ≤ n}

/-- No access to later requests. Each recursive call removes a positive prefix. -/
def requests (ask : Request V) (history : List (Finset V)) (rem : List V) : List ℕ :=
  if h : 0 < rem.length then
    let b := ask history rem.length h
    b.val :: requests ask (history ++ [(rem.take b.val).toFinset]) (rem.drop b.val)
  else []
termination_by rem.length
decreasing_by
  rw [List.length_drop]
  have := (ask history rem.length h).property.1
  omega

omit [Fintype V] in
theorem requests_complete (ask : Request V) (hist : List (Finset V)) (rem : List V) :
    Composition rem.length (requests ask hist rem) := by
  induction hist, rem using requests.induct ask with
  | case1 hist rem h b ih =>
    rw [requests, dif_pos h]
    change Composition _ (b.val :: _)
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact b.property.1
      · exact ih.1 a ht
    · rw [List.sum_cons, ih.2, List.length_drop]
      exact Nat.add_sub_of_le b.property.2
  | case2 hist rem h =>
    rw [requests, dif_neg h]
    exact ⟨by simp, Nat.eq_zero_of_not_pos h |>.symm⟩

theorem adaptive_correct (h : Extension E xs) (ask : Request V) :
    let bs := requests ask [] xs
    Composition (Fintype.card V) bs ∧
    Exact (fun x => xs.idxOf x) Finset.univ bs (cut bs xs) ∧
    cut bs xs ∈ tables E bs := by
  have hc := requests_complete ask [] xs
  rw [h.length] at hc
  exact ⟨hc, online_correct h hc⟩

end Dag
