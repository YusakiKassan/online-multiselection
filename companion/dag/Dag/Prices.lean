import Dag.Slices

/-! Theorem 5. Derive the local prices from the original extension,
including all rank embeddings, local minimality and degree bounds. -/
namespace Dag.Scale.Grid
open Finset Relation Real Intervals Decoding Slices
noncomputable section
variable {g : Grid ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {E : Graph V} {ref : List V} {bs : List ℕ} {d K : ℕ → ℕ}

structure Shape (g : Grid ℕ) where
  start : Finset ℕ → ℕ
  cap : ℕ
  bound : ∀ I ∈ g.cells, start I + I.card ≤ cap
  shape : ∀ I ∈ g.cells, I = Ico (start I) (start I + I.card)
  power : ∀ I ∈ g.cells, I.card = 2^(g.height I)

variable (s : Shape g)

theorem Shape.loc {I} (hi : I ∈ g.cells) (j : ℕ) :
    j ∈ I ↔ s.start I ≤ j ∧ j < s.start I + I.card := by
  conv_lhs => lhs; rw [s.shape I hi]
  exact mem_Ico

omit [DecidableEq V] [Fintype V] in
theorem Shape.fits {I} (hi : I ∈ g.cells) {j : ℕ} (hj : j ∈ I) (ht : j < ref.length) :
    j - s.start I < (slice ref (s.start I) I.card).length := by
  have := (s.loc hi j).mp hj
  simp only [slice,List.length_take,List.length_drop]
  omega

theorem Shape.rank_mem (h : Extension E ref) {I} (hi : I ∈ g.cells) {x : V} :
    x ∈ slice ref (s.start I) I.card ↔ ref.idxOf x ∈ I := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    unfold slice at hj ⊢
    rw [List.getElem_take,List.getElem_drop,List.idxOf_getElem h.nodup,s.loc hi]
    rw [List.length_take] at hj
    omega
  · intro hx
    have lt := List.idxOf_lt_length_iff.mpr (h.mem x)
    have h' := s.fits hi hx lt
    refine List.mem_iff_getElem.mpr ⟨_,h',?_⟩
    unfold slice at h' ⊢
    rw [List.getElem_take,List.getElem_drop]
    apply rank_injective h
    dsimp only
    rw [List.idxOf_getElem h.nodup,Nat.add_sub_of_le ((s.loc hi _).mp hx).1]

theorem Shape.charge_cell (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (G : Geometry g ref.length (PathAt E ref)) (data : ScaleData g d K)
    (small : ∀ i ∈ g.T, width bs i < d i)
    {I : Finset ℕ} (hi : I ∈ g.cells) {m a : ℕ} (ha : 0 < a)
    (ha₁ : a ≤ (g.above m I).card) (ha₂ : a ≤ (g.below m I).card) :
    (a : ℝ) * (3*m - logb 2 (2 * exp 1 * I.card / a)) ≤
      price E bs ref (s.start I) I.card := by
  classical
  let X := slice ref (s.start I) I.card
  let f := (Fin.castLEEmb ha₁).trans ((g.above m I).equivFin.symm.toEmbedding)
  let t := (Fin.castLEEmb ha₂).trans ((g.below m I).equivFin.symm.toEmbedding)
  let u := fun j => (f j).val
  let v := fun j => (t j).val
  have U (j) : (u j ∈ g.T ∧ g.bin (u j) < m) ∧ u j ∈ I ∧ I ⊆ g.cell (u j) :=
    ⟨mem_filter.mp (mem_filter.mp (f j).property).1,(mem_filter.mp (f j).property).2⟩
  have W (j) : (v j ∈ g.T ∧ g.bin (v j) < m) ∧ v j ∈ I ∧
      g.height (g.cell (v j)) + 4*m ≤ g.height I :=
    ⟨mem_filter.mp (mem_filter.mp (t j).property).1,(mem_filter.mp (t j).property).2⟩
  let src := fun j => ref[u j]'(G.real _ (U j).1.1)
  let pos := fun j => v j - s.start I
  have rank (j) : ref.idxOf (src j) = u j := List.idxOf_getElem h.nodup _ _
  have fits (j) : pos j < X.length := s.fits hi (W j).2.1 (G.real _ (W j).1.1)
  have total : X.length ≤ (shift (s.start I) bs).sum := by
    simp only [X,slice,List.length_take,List.length_drop,shift_sum,hc.2,h.length,min_le_right]
  have nd : X.Nodup := (h.nodup.drop).take
  unfold price
  rw [← clip_tables]
  refine transfer_local (rank := fun x => ref.idxOf x) h.2 nd (clip_sum total) ha
    (src := src) (pos := pos) (w := 2*I.card / 2^(4*m)) ?_ ?_ ?_ fits ?_ ?_ ?_ (Nat.div_mul_le_self _ _)
  · exact fun i j eq => f.injective (Subtype.ext
      ((rank i).symm.trans ((congrArg (fun x => ref.idxOf x) eq).trans (rank j))))
  · intro i j eq
    apply t.injective
    apply Subtype.ext
    change v i = v j
    have li := ((s.loc hi _).mp (W i).2.1).1
    have lj := ((s.loc hi _).mp (W j).2.1).1
    unfold pos at eq
    omega
  · intro i
    exact (s.rank_mem h hi).mpr (by rw [rank];exact (U i).2.1)
  · intro i x hx r
    exact G.minimal _ (U i).1.1 _ ((U i).2.2 ((s.rank_mem h hi).mp hx))
      ⟨x,src i,rfl,rank i,r⟩
  · intro i
    apply le_trans _ ((G.degree _ (U i).1.1).trans (Nat.pow_le_pow_right (by decide) (U i).1.2))
    refine card_le_card_of_injOn (fun x => ref.idxOf x) ?_ (rank_injective h).injOn
    intro x hx
    obtain ⟨hx,path⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(U i).2.2 ((s.rank_mem h hi).mp (List.mem_toFinset.mp hx)),?_⟩
    rcases reflTransGen_iff_eq_or_transGen.mp path with rfl | r
    · exact .inl (rank i).symm
    · exact .inr ⟨_,_,rank i,rfl,r⟩
  · intro i
    have hv := (W i).1.1
    have w := (clip_width (shift (s.start I) bs) (fits i)).trans (shift_width _ _ _)
    rw [show s.start I + pos i = v i from Nat.add_sub_of_le ((s.loc hi _).mp (W i).2.1).1] at w
    have ratio : (g.cell (v i)).card * 2^(4*m) ≤ I.card := by
      rw [s.power _ (g.assigned _ hv).1,s.power _ hi,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (W i).2.2
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    apply (Nat.mul_le_mul_right _ (w.trans ((small _ hv).le.trans (data.len _ hv)))).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ratio

def Shape.toPrices (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (G : Geometry g ref.length (PathAt E ref)) (data : ScaleData g d K)
    (small : ∀ i ∈ g.T, width bs i < d i) : g.Prices (L E bs) where
  cost I := price E bs ref (s.start I) I.card
  nonneg I := logb_nonneg (by norm_num) (by
    have ho : Ordered E (slice ref (s.start I) I.card) := (global_ordered h).drop.take
    exact_mod_cast (show 1 ≤ _ from local_pos ho (shift (s.start I) bs)))
  total := by
    intro A sub dis
    have bound := disjoint_prices (global_ordered h) h.nodup bs s.start A (max s.cap ref.length)
      (fun I hi => s.shape I (sub hi))
      (fun I hi => card_pos.mp (by rw [s.power I (sub hi)];positivity))
      (fun I hi => (s.bound I (sub hi)).trans (le_max_left _ _)) dis
    rw [List.take_of_length_le (le_max_right _ _),root_tables h] at bound
    exact bound
  transfer := fun _ hi _ _ _ ha a b => s.charge_cell h hc G data small hi ha a b
end
end Dag.Scale.Grid
