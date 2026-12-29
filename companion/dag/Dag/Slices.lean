import Dag.Construct

/-! Local slices may contain padding on the right. Keep the row numbers
of the original batches and truncate both boundary rows exactly. -/
namespace Dag.Slices
open Finset Real Intervals Decoding
noncomputable section
variable {V : Type*} [DecidableEq V] {E : Graph V} {xs : List V} {bs : List ℕ}

def clip : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, b::l => min b k :: clip (k-b) l

theorem clip_sum {k : ℕ} (hk : k ≤ bs.sum) : (clip k bs).sum = k := by
  induction bs generalizing k with
  | nil => simp at hk; simp [clip,hk]
  | cons b l ih =>
    rw [List.sum_cons] at hk
    rw [clip,List.sum_cons,ih (by omega)]; omega

theorem shift_sum (a : ℕ) : (shift a bs).sum = bs.sum - a := by
  induction bs generalizing a with
  | nil => simp [shift]
  | cons b l ih => rw [shift,List.sum_cons,List.sum_cons,ih]; omega

theorem clip_cut (bs : List ℕ) {k : ℕ} (hl : xs.length ≤ k) :
    cut (clip k bs) xs = cut bs xs := by
  induction bs generalizing xs k with
  | nil => rfl
  | cons b l ih =>
    have ht : xs.take (min b k) = xs.take b := by
      rw [← List.take_take,List.take_of_length_le hl]
    have hd : xs.drop (min b k) = xs.drop b := by
      rcases le_total b k with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h,List.drop_eq_nil_of_le hl,List.drop_eq_nil_of_le (hl.trans h)]
    rw [clip,cut,cut,ht,hd,ih (by rw [List.length_drop];omega)]

theorem clip_tables (E : Graph V) (bs : List ℕ) (xs : List V) :
    localTables E (clip xs.length bs) xs = localTables E bs xs := by
  ext t
  rw [mem_local,mem_local]
  exact exists_congr fun ys => and_congr_right fun h => by rw [clip_cut bs h.length_eq.le]

theorem clip_width (bs : List ℕ) {i k : ℕ} (h : i < k) :
    width (clip k bs) i ≤ width bs i := by
  induction bs generalizing i k with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [clip,width,width]
    by_cases hi : i < b
    · rw [if_pos (lt_min hi h),if_pos hi]; exact min_le_left _ _
    · rw [if_neg (by omega),if_neg hi,min_eq_left (by omega)]
      exact ih (by omega)

theorem shift_width (bs : List ℕ) (a i : ℕ) :
    width (shift a bs) i ≤ width bs (a+i) := by
  induction bs generalizing a i with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [shift,width,width]
    by_cases hl : a+i < b
    · rw [if_pos (by omega),if_pos hl]; omega
    · rw [if_neg (by omega),if_neg hl,← show (a-b)+(i-(b-a)) = a+i-b by omega]
      exact ih _ _

def slice (xs : List V) (a d : ℕ) := (xs.drop a).take d
def price (E : Graph V) (bs : List ℕ) (xs : List V) (a d : ℕ) :=
  logb 2 (localTables E (shift a bs) (slice xs a d)).card

theorem concatenate {ys : List V} (ho : Ordered E (xs ++ ys)) (nd : (xs ++ ys).Nodup)
    (bs : List ℕ) :
    logb 2 (localTables E bs xs).card + logb 2 (localTables E (shift xs.length bs) ys).card ≤
      logb 2 (localTables E bs (xs ++ ys)).card := by
  obtain ⟨l,r,_⟩ := List.pairwise_append.mp ho
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (local_pos (E := E) l bs)
  have hq := Nat.cast_pos (α := ℝ) |>.mpr (local_pos (E := E) r (shift xs.length bs))
  rw [← logb_mul hp.ne' hq.ne',← Nat.cast_mul]
  exact logb_le_logb_of_le (by norm_num) (by rw [Nat.cast_mul]; exact mul_pos hp hq) (Nat.cast_le.mpr (local_product ho nd _))

theorem monotone (ho : Ordered E xs) (nd : xs.Nodup) (bs : List ℕ) {a d : ℕ} (h : a ≤ d) :
    logb 2 (localTables E bs (xs.take a)).card ≤ logb 2 (localTables E bs (xs.take d)).card := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have ord := List.Pairwise.take (i := a+u) ho
  have hn := List.Pairwise.take (i := a+u) nd
  rw [List.take_add] at ord hn ⊢
  exact le_add_of_nonneg_right (logb_nonneg (by norm_num) (by
    exact_mod_cast (show 1 ≤ _ from local_pos (E := E) (List.pairwise_append.mp ord).2.1 _)))
    |>.trans (concatenate ord hn bs)

theorem prefix_price (ho : Ordered E xs) (nd : xs.Nodup) (bs : List ℕ) (a d : ℕ) :
    logb 2 (localTables E bs (xs.take a)).card + price E bs xs a d ≤
      logb 2 (localTables E bs (xs.take (a+d))).card := by
  have ord := List.Pairwise.take (i := a+d) ho
  have hn := List.Pairwise.take (i := a+d) nd
  rw [List.take_add] at ord hn ⊢
  unfold price slice
  rcases le_total a xs.length with h | h
  · simpa only [List.length_take,min_eq_left h] using concatenate ord hn bs
  · have z (t : List ℕ) : localTables E t ([] : List V) = {cut t []} := by
      ext q
      simp [mem_local,Ordered,eq_comm]
    rw [List.drop_eq_nil_of_le h,List.take_nil,List.append_nil,z,card_singleton,
      Nat.cast_one,logb_one,add_zero]

theorem disjoint_prices (ho : Ordered E xs) (nd : xs.Nodup) (bs : List ℕ)
    (start : Finset ℕ → ℕ) (s : Finset (Finset ℕ)) (cap : ℕ)
    (shape : ∀ I ∈ s, I = Ico (start I) (start I + I.card))
    (pos : ∀ I ∈ s, I.Nonempty)
    (bound : ∀ I ∈ s, start I + I.card ≤ cap)
    (disj : (↑s : Set (Finset ℕ)).PairwiseDisjoint id) :
    ∑ I ∈ s, price E bs xs (start I) I.card ≤
      logb 2 (localTables E bs (xs.take cap)).card := by
  induction s using Finset.strongInductionOn generalizing cap with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | h
    · rw [e,sum_empty]
      exact logb_nonneg (by norm_num) (by
        exact_mod_cast (show 1 ≤ _ from local_pos (E := E) (List.Pairwise.take ho) _))
    obtain ⟨I,hi,last⟩ := exists_max_image s start h
    have small (J) (hj : J ∈ s.erase I) : start J + J.card ≤ start I := by
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      by_contra! gt
      have hI : start I ∈ I := by
        conv_lhs => rw [shape I hi]
        exact mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (card_pos.mpr (pos I hi))⟩
      have hJ : start I ∈ J := by
        conv_lhs => rw [shape J hj]
        exact mem_Ico.mpr ⟨last J hj,gt⟩
      exact disjoint_left.mp (disj hj hi ne) hJ hI
    have previous := ih _ (erase_ssubset hi) (start I)
      (fun J hj => shape J (mem_of_mem_erase hj)) (fun J hj => pos J (mem_of_mem_erase hj))
      small (fun _ hj _ hk e => disj (mem_of_mem_erase hj) (mem_of_mem_erase hk) e)
    rw [← sum_erase_add _ _ hi]
    exact (add_le_add previous (le_refl (price E bs xs (start I) I.card))).trans
      ((prefix_price ho nd bs (start I) I.card).trans (monotone ho nd bs (bound I hi)))
end
end Dag.Slices
