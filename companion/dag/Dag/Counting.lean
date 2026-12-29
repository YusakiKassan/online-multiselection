import Dag.Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting extensions with given answers and with independent predecessor gaps. -/
namespace Dag
open Finset Relation
variable {V : Type*} [DecidableEq V]

/-- All lists obtained by permuting labels independently inside each output set. -/
noncomputable def refinements : List (Finset V) → Finset (List V)
  | [] => {[]}
  | t :: ts =>
    (t.toList.permutations.toFinset ×ˢ refinements ts).image (fun u => u.1 ++ u.2)

def ambiguity (bs : List ℕ) := (bs.map Nat.factorial).prod

theorem refinement_count {xs : List V} {bs : List ℕ}
    (hn : xs.Nodup) (hl : bs.sum = xs.length) :
    xs ∈ refinements (cut bs xs) ∧ (refinements (cut bs xs)).card ≤ ambiguity bs := by
  induction bs generalizing xs with
  | nil =>
    have e : xs = [] := List.length_eq_zero_iff.mp hl.symm
    simp [e, cut, refinements, ambiguity]
  | cons b bs ih =>
    rw [List.sum_cons] at hl
    have nt : (xs.take b).Nodup := List.Pairwise.take hn
    have ht : (xs.take b).toFinset.card = b := by
      rw [List.toFinset_card_of_nodup nt, List.length_take, min_eq_left (by omega)]
    obtain ⟨hm, hc⟩ := ih (xs := xs.drop b) (List.Pairwise.drop hn)
      (by rw [List.length_drop]; omega)
    rw [cut, refinements]
    constructor
    · refine mem_image.mpr ⟨(xs.take b, xs.drop b), mem_product.mpr ⟨?_, hm⟩,
        List.take_append_drop _ _⟩
      rw [List.mem_toFinset, List.mem_permutations,
        List.perm_ext_iff_of_nodup nt (nodup_toList _)]
      simp
    · apply card_image_le.trans
      rw [card_product]
      change _ ≤ b.factorial * ambiguity bs
      apply Nat.mul_le_mul _ hc
      exact (List.toFinset_card_le _).trans (by simp [List.length_permutations, ht])

variable [Fintype V] {E : Graph V} {xs : List V} {bs : List ℕ}

theorem extension_fibres (E : Graph V) (hb : Composition (Fintype.card V) bs) :
    (extensions E).card ≤ M E bs * ambiguity bs := by
  have hf : Set.MapsTo (cut bs) (extensions E : Set (List V)) (tables E bs) :=
    fun ys hy => mem_tables.mpr ⟨ys, mem_extensions.mp hy, rfl⟩
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ _t ∈ tables E bs, ambiguity bs := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ys, hy, rfl⟩ := mem_tables.mp ht
      apply le_trans _ (refinement_count hy.nodup (hb.2.trans hy.length.symm)).2
      apply card_le_card
      intro zs hz
      obtain ⟨hz', he⟩ := mem_filter.mp hz
      have h := mem_extensions.mp hz'
      rw [← he]
      exact (refinement_count h.nodup (hb.2.trans h.length.symm)).1
    _ = _ := by simp [M]

/-- Independent backwards windows. The bound on every predecessor is exactly
the distance condition in Theorem 5, with slots numbered from zero. -/
structure Windows (E : Graph V) (xs : List V) (d : V → ℕ) : Prop where
  pos : ∀ x, 1 ≤ d x
  left : ∀ x, d x ≤ xs.idxOf x + 1
  pred : ∀ x y, TransGen E x y → xs.idxOf x + d y ≤ xs.idxOf y

/-- A weakly increasing key sequence is determined by its strictly
increasing sequence after adding the index. -/
private def keyCode (ys : List V) (f : V → ℕ) : List ℕ :=
  ys.map (fun x => f x + ys.idxOf x)

private theorem sorted_code {f : V → ℕ} {ys : List V}
    (h : Extension (fun x y => f x < f y) ys) :
    (keyCode ys f).Sorted (· < ·) := by
  unfold keyCode
  unfold List.Sorted
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ h.ranked
  intro x y hxy
  have hle : f x ≤ f y := le_of_not_gt (fun hyx => (h.2 y x hyx).not_ge hxy.le)
  exact Nat.add_lt_add_of_le_of_lt hle hxy

private theorem decode {f g : V → ℕ} {ys : List V}
    (hf : Extension (fun x y => f x < f y) ys)
    (hg : Extension (fun x y => g x < g y) ys)
    (eq : (keyCode ys f).toFinset = (keyCode ys g).toFinset) : f = g := by
  have he := (sorted_code hf).eq_of_mem_iff (sorted_code hg)
    (fun a => by simpa only [List.mem_toFinset] using
      (show a ∈ (keyCode ys f).toFinset ↔ a ∈ (keyCode ys g).toFinset by rw [eq]))
  funext x
  exact Nat.add_right_cancel (List.map_inj_left.mp he x (hf.mem x))

/-- Sort coordinates into a compatible extension. Ties may be broken arbitrarily. -/
private theorem coordinate_order (f : V → ℕ) (hf : ∀ x y, E x y → f x < f y) :
    ∃ ys, Extension E ys ∧ Extension (fun x y => f x < f y) ys := by
  have ha : Acyclic (fun x y => f x < f y) :=
    fun _ p => lt_irrefl _ (path_strict (r := f) (fun _ _ h => h) p)
  obtain ⟨ys, h⟩ := (acyclic_iff_extension _).mp ha
  exact ⟨ys, ⟨h.1, fun x y e => h.2 _ _ (hf x y e)⟩, h⟩

theorem window_count (h : Extension E xs) {d : V → ℕ} (w : Windows E xs d) :
    ∏ x, d x ≤ (extensions E).card * 4 ^ Fintype.card V := by
  classical
  let box := fun x => Icc (xs.idxOf x + 1 - d x) (xs.idxOf x)
  let fs := Fintype.piFinset (δ := fun _ : V => ℕ) box
  have hcard : fs.card = ∏ x, d x := by
    rw [Fintype.card_piFinset]
    refine prod_congr rfl fun x _ => ?_
    unfold box
    rw [Nat.card_Icc]
    have := w.left x
    omega
  have bounds : ∀ f ∈ fs, ∀ x, xs.idxOf x + 1 - d x ≤ f x ∧ f x ≤ xs.idxOf x :=
    fun _ hf x => mem_Icc.mp (Fintype.mem_piFinset.mp hf x)
  have ex : ∀ f ∈ fs, ∃ ys, Extension E ys ∧ Extension (fun x y => f x < f y) ys := by
    intro f hf
    apply coordinate_order
    intro x y e
    have hp := w.pred x y (.single e)
    have hx : f x ≤ xs.idxOf x := (bounds f hf x).2
    have hy : xs.idxOf y + 1 - d y ≤ f y := (bounds f hf y).1
    apply lt_of_le_of_lt hx
    apply lt_of_lt_of_le _ hy
    omega
  choose! order ho hs using ex
  let enc := fun f => (order f, (keyCode (order f) f).toFinset)
  let codes := (range (2 * Fintype.card V)).powerset
  have maps : Set.MapsTo enc (↑fs) (↑(extensions E ×ˢ codes)) := by
    intro f hf
    refine mem_product.mpr ⟨mem_extensions.mpr (ho f hf), mem_powerset.mpr ?_⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    apply mem_range.mpr
    have h1 := List.idxOf_lt_length_iff.mpr (h.mem x)
    have h2 := List.idxOf_lt_length_iff.mpr ((ho f hf).mem x)
    rw [h.length] at h1
    rw [(ho f hf).length] at h2
    have hx : f x ≤ xs.idxOf x := (bounds f hf x).2
    change f x + (order f).idxOf x < _
    apply lt_of_le_of_lt (Nat.add_le_add_right hx _)
    omega
  have inj : Set.InjOn enc (↑fs) := by
    intro f hf g hg e
    obtain ⟨eo, ec⟩ := Prod.mk.inj e
    rw [← eo] at ec
    exact decode (hs f hf) (eo.symm ▸ hs g hg) ec
  have hh := card_le_card_of_injOn enc maps inj
  rw [hcard, card_product, card_powerset, card_range, pow_mul] at hh
  exact hh

theorem window_table_count (h : Extension E xs) {d : V → ℕ} (w : Windows E xs d)
    (hb : Composition (Fintype.card V) bs) :
    ∏ x, d x ≤ M E bs * ambiguity bs * 4 ^ Fintype.card V :=
  (window_count h w).trans (Nat.mul_le_mul_right _ (extension_fibres E hb))

end Dag
