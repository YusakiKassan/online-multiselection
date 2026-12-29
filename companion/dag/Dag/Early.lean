import Dag.Dyadic

/-! The predecessor side of Lemma 4. Move late minimal elements to
earlier slots. Isolate them together with the prefix, so each has only
itself as a closed descendant in the resulting first part. -/
namespace Dag.Scale
open Finset Real Relation Grid Slices Intervals Decoding
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {ref : List V}
  {E : Graph V} {bs : List ℕ} {lo q hi a w : ℕ} {S T : Finset ℕ}

omit [Fintype V] in
theorem first_part {xs ys zs : List V}
    (perm : (ys ++ zs).Perm xs) (nd : xs.Nodup)
    (ord : Ordered E (ys ++ zs)) (bs : List ℕ) :
    (localTables E bs ys).card ≤ (localTables E bs xs).card := by
  have e : localTables E bs (ys ++ zs) = localTables E bs xs := by
    ext t
    rw [mem_local,mem_local]
    exact exists_congr fun us => and_congr ⟨fun e => e.trans perm, fun e => e.trans perm.symm⟩ Iff.rfl
  rw [← e]
  have prod := local_product ord (perm.nodup_iff.mpr nd) bs
  have hp := local_pos (E := E) (List.pairwise_append.mp ord).2.1 (shift ys.length bs)
  exact (Nat.le_mul_of_pos_right _ hp).trans prod

theorem early_price (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (lq : lo ≤ q) (qh : q ≤ hi) (cap : hi ≤ ref.length)
    (src : ∀ i ∈ S, q ≤ i ∧ i < hi ∧ ∀ p, PathAt E ref p i → p < lo)
    (tgt : ∀ j ∈ T, lo ≤ j ∧ j < q ∧ width bs j ≤ w)
    (ha : 0 < a) (cs : a ≤ S.card) (ct : a ≤ T.card) :
    (a:ℝ) * (0 - logb 2 (2 * exp 1 * w / a)) ≤ price E bs ref lo (hi-lo) := by
  classical
  let xs := slice ref lo (hi-lo)
  let P := fun x : V => decide (ref.idxOf x < q ∨ ref.idxOf x ∈ S)
  let us := xs.filter P
  let vs := xs.filter fun x => !(P x)
  let size := shift lo bs
  have bounds (x : V) : x ∈ xs ↔ lo ≤ ref.idxOf x ∧ ref.idxOf x < hi := by
    constructor
    · intro hx
      obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hx
      unfold xs slice at hi' ⊢
      rw [List.getElem_take,List.getElem_drop,List.idxOf_getElem h.nodup]
      rw [List.length_take] at hi'
      omega
    · rintro ⟨l,r⟩
      have hx := List.idxOf_lt_length_iff.mpr (h.mem x)
      refine List.mem_iff_getElem.mpr ⟨ref.idxOf x - lo,by
        simp only [xs,slice,List.length_take,List.length_drop];omega,?_⟩
      unfold xs slice
      rw [List.getElem_take,List.getElem_drop]
      apply rank_injective h
      dsimp only
      rw [List.idxOf_getElem h.nodup,Nat.add_sub_of_le l]
  have inU (x : V) : x ∈ us ↔ x ∈ xs ∧ (ref.idxOf x < q ∨ ref.idxOf x ∈ S) := by
    simp [us,P]
  have ho : Ordered E xs := (global_ordered h).drop.take
  have nd : xs.Nodup := h.nodup.drop.take
  have nu : us.Nodup := nd.filter _
  have perm : (us ++ vs).Perm xs := List.filter_append_perm _ _
  have ord : Ordered E (us ++ vs) := by
    refine List.pairwise_append.mpr ⟨ho.filter _,ho.filter _,?_⟩
    intro x hx y hy e
    have hy' : y ∈ xs ∧ ¬ (ref.idxOf y < q ∨ ref.idxOf y ∈ S) := by
      simpa only [vs,List.mem_filter,P,Bool.not_eq_true',decide_eq_false_iff_not] using hy
    rcases ((inU x).mp hx).2 with hx' | hx'
    · exact hy'.2 (.inl ((h.2 _ _ e).trans hx'))
    · exact ((bounds _).mp hy'.1).1.not_gt
        ((src _ hx').2.2 _ ⟨_,_,rfl,rfl,.single e⟩)
  have lim : q-lo ≤ us.length := by
    have sub : Ico lo q ⊆ us.toFinset.image (fun x => ref.idxOf x) := by
      intro j hj
      obtain ⟨hp,hu⟩ := mem_Ico.mp hj
      have hj' : j < ref.length := by omega
      refine mem_image.mpr ⟨ref[j],List.mem_toFinset.mpr ?_,List.idxOf_getElem h.nodup _ _⟩
      rw [inU,bounds,List.idxOf_getElem h.nodup]
      exact ⟨⟨hp,by omega⟩,.inl hu⟩
    rw [← Nat.card_Ico]
    exact (card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le _))
  let f := (Fin.castLEEmb cs).trans S.equivFin.symm.toEmbedding
  let t := (Fin.castLEEmb ct).trans T.equivFin.symm.toEmbedding
  let u := fun j => (f j).val
  let v := fun j => (t j).val
  have U (j) : q ≤ u j ∧ u j < hi ∧ ∀ p, PathAt E ref p (u j) → p < lo :=
    src _ (f j).property
  have W (j) : lo ≤ v j ∧ v j < q ∧ width bs (v j) ≤ w := tgt _ (t j).property
  let label := fun j => ref[u j]'((U j).2.1.trans_le cap)
  let pos := fun j => v j - lo
  have rank (j) : ref.idxOf (label j) = u j := List.idxOf_getElem h.nodup _ _
  have fits (j) : pos j < us.length := by have := W j; unfold pos; omega
  have total : us.length ≤ size.sum := by
    apply (List.length_filter_le _ _).trans
    simp only [size,xs,slice,List.length_take,List.length_drop,shift_sum,hc.2,h.length,min_le_right]
  have mini (i) (x) (hx : x ∈ us) (r : TransGen E x (label i)) : False :=
    ((bounds x).mp ((inU x).mp hx).1).1.not_gt ((U i).2.2 _ ⟨x,_,rfl,rank i,r⟩)
  have out (i) : (future E us.toFinset (label i)).card ≤ 2^0 := by
    apply le_trans (card_le_card (t := {label i}) ?_) (by simp)
    intro y hy
    obtain ⟨hy,path⟩ := mem_filter.mp hy
    rcases reflTransGen_iff_eq_or_transGen.mp path with e | r
    · exact mem_singleton.mpr e
    have lt := h.path r
    rw [rank] at lt
    rcases ((inU _).mp (List.mem_toFinset.mp hy)).2 with less | more
    · exact (lt.not_ge (less.le.trans (U i).1)).elim
    exact ((lq.trans (U i).1).not_gt ((src _ more).2.2 _ ⟨_,_,rank i,rfl,r⟩)).elim
  have count := first_part perm nd ord size
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (local_pos (E := E) (List.pairwise_append.mp ord).1 size)
  apply le_trans _ (logb_le_logb_of_le (b := 2) (by norm_num) hp (Nat.cast_le.mpr count))
  rw [← clip_tables]
  have tr := transfer_local (rank := fun x => ref.idxOf x) h.2 nu (clip_sum total) ha
    (src := label) (pos := pos) (m := 0) (w := w) (N := w)
    (fun i j eq => f.injective (Subtype.ext ((rank i).symm.trans
      ((congrArg (fun x => ref.idxOf x) eq).trans (rank j)))))
    (by
      intro i j e
      apply t.injective
      apply Subtype.ext
      change v i = v j
      have := W i
      have := W j
      unfold pos at e
      omega)
    (by
      intro i
      rw [inU,bounds,rank]
      exact ⟨⟨lq.trans (U i).1,(U i).2.1⟩,.inr (f i).property⟩)
    fits mini out (by
      intro i
      have e := (clip_width size (fits i)).trans (shift_width _ _ _)
      rw [show lo + pos i = v i from Nat.add_sub_of_le (W i).1] at e
      exact e.trans (W i).2.2) (by simp;omega)
  simpa only [Nat.cast_zero,mul_zero] using tr
end
end Dag.Scale
