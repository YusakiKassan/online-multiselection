import Dag.Joint

/-! Section 2. Local counting on a partition into consecutive rank intervals.
Keep empty intersections in the original row positions. -/
namespace Dag.Intervals
open Finset Real
variable {V : Type*} [DecidableEq V]

def shift : ℕ → List ℕ → List ℕ
  | _, [] => []
  | n, b :: bs => (b-n) :: shift (n-b) bs

theorem restrict_cut (bs : List ℕ) (xs ys : List V) (s : Finset V)
    (hx : ∀ x ∈ xs, x ∈ s) (hy : ∀ y ∈ ys, y ∉ s) :
    (cut bs (xs ++ ys)).map (fun t => s ∩ t) = cut bs xs ∧
    (cut bs (xs ++ ys)).map (fun t => t \ s) = cut (shift xs.length bs) ys := by
  induction bs generalizing xs ys with
  | nil => simp [cut, shift]
  | cons b bs ih =>
    obtain ⟨hl,hr⟩ := ih (xs.drop b) (ys.drop (b-xs.length))
      (fun x h => hx x (List.drop_subset _ _ h)) (fun y h => hy y (List.drop_subset _ _ h))
    rw [List.length_drop] at hr
    have left : (xs.take b).toFinset ⊆ s :=
      fun x h => hx x (List.take_subset _ _ (List.mem_toFinset.mp h))
    have right : Disjoint s (ys.take (b-xs.length)).toFinset :=
      disjoint_left.mpr fun x h k => hy x (List.take_subset _ _ (List.mem_toFinset.mp k)) h
    simp only [cut, shift, List.take_append, List.drop_append, List.toFinset_append,
      List.map_cons, hl, hr, List.cons.injEq, and_true]
    constructor
    · rw [inter_union_distrib_left, inter_eq_right.mpr left,
        disjoint_iff_inter_eq_empty.mp right, union_empty]
    · ext x
      simp only [mem_sdiff, mem_union]
      have h1 := @left x
      have h2 := @disjoint_left.mp right x
      tauto

/-- Only edges whose endpoints both occur in the interval are tested. -/
def Ordered (E : Graph V) (ys : List V) := ys.Pairwise (fun x y => ¬ E y x)

noncomputable def localTables (E : Graph V) (bs : List ℕ) (xs : List V) := by
  classical
  exact (xs.permutations.toFinset.filter (Ordered E)).image (cut bs)

variable {E : Graph V} {xs ys : List V} {bs : List ℕ}

theorem mem_local {t : List (Finset V)} :
    t ∈ localTables E bs xs ↔ ∃ zs, zs.Perm xs ∧ Ordered E zs ∧ cut bs zs = t := by
  classical
  simp only [localTables, mem_image, mem_filter, List.mem_toFinset, List.mem_permutations,
    and_assoc]

theorem local_pos (h : Ordered E xs) (bs : List ℕ) :
    0 < (localTables E bs xs).card :=
  card_pos.mpr ⟨_, mem_local.mpr ⟨xs, .refl _, h, rfl⟩⟩

theorem local_product (ho : Ordered E (xs ++ ys)) (hn : (xs ++ ys).Nodup) (bs : List ℕ) :
    (localTables E bs xs).card * (localTables E (shift xs.length bs) ys).card ≤
    (localTables E bs (xs ++ ys)).card := by
  let read := fun t : List (Finset V) =>
    (t.map (fun z => xs.toFinset ∩ z), t.map (fun z => z \ xs.toFinset))
  rw [← card_product]
  apply card_le_card_of_surjOn read
  rintro ⟨l,r⟩ h
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨us, pu, ou, eq₁⟩ := mem_local.mp hl
  obtain ⟨vs, pv, ov, eq₂⟩ := mem_local.mp hr
  have comb : Ordered E (us ++ vs) := List.pairwise_append.mpr
    ⟨ou, ov, fun a ha b hb =>
      (List.pairwise_append.mp ho).2.2 a (pu.mem_iff.mp ha) b (pv.mem_iff.mp hb)⟩
  refine ⟨cut bs (us ++ vs), mem_local.mpr ⟨_, pu.append pv, comb, rfl⟩, ?_⟩
  have hy : ∀ y ∈ vs, y ∉ xs.toFinset := by
    intro y h1 h2
    exact (List.nodup_append.mp hn).2.2 y (List.mem_toFinset.mp h2) y (pv.mem_iff.mp h1) rfl
  obtain ⟨h₁,h₂⟩ := restrict_cut bs us vs xs.toFinset
    (fun _ h => List.mem_toFinset.mpr (pu.mem_iff.mp h)) hy
  rw [pu.length_eq] at h₂
  exact Prod.ext (h₁.trans eq₁) (h₂.trans eq₂)

variable [Fintype V]

theorem global_ordered (h : Extension E xs) : Ordered E xs :=
  h.ranked.imp fun {_ _} hxy e => hxy.not_ge (h.2 _ _ e).le

theorem root_tables (h : Extension E xs) (bs : List ℕ) :
    localTables E bs xs = tables E bs := by
  ext t
  rw [mem_local, mem_tables]
  constructor
  · rintro ⟨zs, hz, ho, he⟩
    refine ⟨zs, ⟨hz.trans h.1, ?_⟩, he⟩
    intro x y e
    have hx := List.idxOf_lt_length_iff.mpr (hz.mem_iff.mpr (h.mem x))
    have hy := List.idxOf_lt_length_iff.mpr (hz.mem_iff.mpr (h.mem y))
    by_contra! hle
    rcases hle.eq_or_lt with eq | lt
    · have eq' : zs[zs.idxOf x] = zs[zs.idxOf y] := by simp only [eq]
      rw [List.getElem_idxOf hx, List.getElem_idxOf hy] at eq'
      exact (h.2 _ _ e).ne (congrArg (fun z => xs.idxOf z) eq')
    · have he' := List.pairwise_iff_getElem.mp ho _ _ hy hx lt
      rw [List.getElem_idxOf hy, List.getElem_idxOf hx] at he'
      exact he' e
  · rintro ⟨zs, hz, he⟩
    exact ⟨zs, hz.1.trans h.1.symm, global_ordered hz, he⟩

/-- Each Boolean selects an interval to charge. Unselected blocks fill gaps. -/
def labels (parts : List (Bool × List V)) := parts.flatMap Prod.snd

noncomputable def budget (E : Graph V) : List ℕ → List (Bool × List V) → ℝ
  | _, [] => 0
  | bs, (useIt, us) :: parts =>
    (if useIt then logb 2 (localTables E bs us).card else 0) +
      budget E (shift us.length bs) parts

omit [Fintype V] in
theorem local_accounting {parts : List (Bool × List V)}
    (ho : Ordered E (labels parts)) (hn : (labels parts).Nodup) (bs : List ℕ) :
    budget E bs parts ≤ logb 2 (localTables E bs (labels parts)).card := by
  induction parts generalizing bs with
  | nil =>
    exact logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ _ from local_pos ho bs))
  | cons head parts ih =>
    rcases head with ⟨useIt, us⟩
    change Ordered E (us ++ labels parts) at ho
    change (us ++ labels parts).Nodup at hn
    obtain ⟨hu,hv,_⟩ := List.pairwise_append.mp ho
    have h1 := local_pos (E := E) (xs := us) hu bs
    have h2 := local_pos (E := E) (xs := labels parts) hv (shift us.length bs)
    have cnt := Nat.cast_le (α := ℝ) |>.mpr (local_product ho hn bs)
    rw [Nat.cast_mul] at cnt
    have hh := logb_le_logb_of_le (b := 2) (by norm_num)
      (mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)) cnt
    rw [logb_mul (Nat.cast_pos.mpr h1).ne' (Nat.cast_pos.mpr h2).ne'] at hh
    rw [budget]
    apply le_trans _ hh
    apply add_le_add _ (ih hv (List.nodup_append.mp hn).2.1 _)
    split
    · exact le_rfl
    · exact logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ _ from h1))

theorem disjoint_budget {parts : List (Bool × List V)}
    (h : Extension E (labels parts)) (bs : List ℕ) :
    budget E bs parts ≤ L E bs := by
  have hl := local_accounting (global_ordered h) h.nodup bs
  rw [root_tables h] at hl
  exact hl
end Dag.Intervals
