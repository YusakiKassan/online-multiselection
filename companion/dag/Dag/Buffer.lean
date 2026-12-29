import Dag.Online
import Dag.Joint

/-! Section 2. One level of the buffering schedule and its one-bit encoding. -/
namespace Dag.Buffer
open Finset

/-- The max with a makes the definition total on illegal inputs.
On legal inputs a ≤ R, the second branch of the paper takes exactly R. -/
def fetch (B a R : ℕ) : ℕ :=
  if R - max a B < B then max R a else max a B

theorem fetch_spec {B a R : ℕ} (hB : 0 < B) (ha : 0 < a) (hR : B ≤ R)
    (hle : a ≤ R) :
    let t := fetch B a R
    a ≤ t ∧ B ≤ t ∧ t ≤ R ∧ t - a < 2 * B ∧ (R - t = 0 ∨ B ≤ R - t) := by
  unfold fetch
  split <;> simp only <;> omega

/-- u is the already committed prefix, R the untouched suffix length. -/
def schedule (B : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | u, R, b :: bs =>
    if b ≤ u then schedule B (u-b) R bs
    else
      let t := fetch B (b-u) R
      t :: schedule B (t-(b-u)) (R-t) bs

theorem schedule_spec {B : ℕ} (hB : 0 < B) (bs : List ℕ) (u R : ℕ)
    (hs : bs.sum = u + R) (hr : R = 0 ∨ B ≤ R) :
    (schedule B u R bs).sum = R ∧ ∀ t ∈ schedule B u R bs, B ≤ t := by
  induction bs generalizing u R with
  | nil => simp at hs; simp [schedule]; omega
  | cons b bs ih =>
    rw [List.sum_cons] at hs
    rw [schedule]
    split
    · exact ih _ _ (by omega) hr
    · obtain ⟨h1,h2,h3,_,h4⟩ :=
        fetch_spec (a := b-u) (R := R) hB (by omega) (by omega) (by omega)
      obtain ⟨he, ht⟩ := ih (fetch B (b-u) R - (b-u)) _ (by omega) h4
      simp only [List.sum_cons, he, Nat.add_sub_of_le h3, List.mem_cons, true_and]
      intro t h
      rcases h with rfl | h
      · exact h2
      · exact ht _ h

variable {V : Type*} [DecidableEq V]

/-- One bit per label: it is set if the label came from the old buffer. -/
def tags (B : ℕ) : ℕ → ℕ → List ℕ → List V → Finset V
  | _, _, [], _ => ∅
  | u, R, b :: bs, xs =>
    (xs.take (min b u)).toFinset ∪
    if b ≤ u then tags B (u-b) R bs (xs.drop b)
    else
      let t := fetch B (b-u) R
      tags B (t-(b-u)) (R-t) bs (xs.drop b)

private theorem tags_subset (B u R : ℕ) (bs : List ℕ) (xs : List V) :
    tags B u R bs xs ⊆ xs.toFinset := by
  induction bs generalizing u R xs with
  | nil => simp [tags]
  | cons b bs ih =>
    rw [tags]
    apply union_subset
    · exact fun _ h => List.mem_toFinset.mpr
        (List.take_subset _ _ (List.mem_toFinset.mp h))
    · have sub : (xs.drop b).toFinset ⊆ xs.toFinset :=
        fun _ h => List.mem_toFinset.mpr (List.drop_subset _ _ (List.mem_toFinset.mp h))
      split <;> exact Subset.trans (ih _ _ _) sub

private theorem pieces {xs : List V} (hn : xs.Nodup) {a b : ℕ} (hab : a ≤ b)
    {z : Finset V} (hz : z ⊆ (xs.drop b).toFinset) :
    let t := (xs.take b).toFinset
    let bits := (xs.take a).toFinset ∪ z
    (xs.take a).toFinset = t ∩ bits ∧
    ((xs.drop a).take (b-a)).toFinset = t \ bits ∧ z = bits \ t := by
  let l := (xs.take a).toFinset
  let m := ((xs.drop a).take (b-a)).toFinset
  have eq : (xs.take b).toFinset = l ∪ m := by
    unfold l m
    rw [← List.toFinset_append, ← List.take_add, Nat.add_sub_of_le hab]
  have dis : Disjoint l m := by
    rw [disjoint_left]
    exact fun _ h1 h2 => List.disjoint_take_drop hn (le_refl a)
      (List.mem_toFinset.mp h1) (List.take_subset _ _ (List.mem_toFinset.mp h2))
  have dis' : Disjoint (xs.take b).toFinset z := by
    rw [disjoint_left]
    exact fun _ h1 h2 => List.disjoint_take_drop hn (le_refl b)
      (List.mem_toFinset.mp h1) (List.mem_toFinset.mp (hz h2))
  rw [eq] at dis' ⊢
  change l = (l ∪ m) ∩ (l ∪ z) ∧ m = (l ∪ m) \ (l ∪ z) ∧ z = (l ∪ z) \ (l ∪ m)
  rw [disjoint_left] at dis dis'
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_union, mem_inter, mem_sdiff] <;>
    specialize dis (a := x) <;> specialize dis' (a := x) <;>
    simp only [mem_union] at dis' <;> tauto

/-- The first component of this table is the as yet undelivered part
of the already opened internal batch. -/
def pending (B u R : ℕ) (bs : List ℕ) (xs : List V) :=
  (xs.take u).toFinset :: cut (schedule B u R bs) (xs.drop u)

private theorem combine {xs : List V} {a b : ℕ} (h : a ≤ b) :
    (xs.take b).toFinset =
      (xs.take a).toFinset ∪ ((xs.drop a).take (b-a)).toFinset := by
  rw [← List.toFinset_append, ← List.take_add, Nat.add_sub_of_le h]

theorem decode {B u R : ℕ} {bs : List ℕ} {xs ys : List V}
    (nx : xs.Nodup) (ny : ys.Nodup)
    (len : bs.sum = u + R)
    (same : cut bs xs = cut bs ys) (bits : tags B u R bs xs = tags B u R bs ys) :
    pending B u R bs xs = pending B u R bs ys := by
  induction bs generalizing u R xs ys with
  | nil =>
    simp at len
    simp [pending, show u = 0 by omega, schedule, cut]
  | cons b bs ih =>
    rw [List.sum_cons] at len
    obtain ⟨head, tail⟩ := List.cons.inj same
    rw [tags, tags] at bits
    let a := min b u
    have step (u' R' : ℕ) (he : bs.sum = u' + R')
        (heq : (xs.take a).toFinset ∪ tags B u' R' bs (xs.drop b) =
          (ys.take a).toFinset ∪ tags B u' R' bs (ys.drop b)) :
        (xs.take a).toFinset = (ys.take a).toFinset ∧
        ((xs.drop a).take (b-a)).toFinset = ((ys.drop a).take (b-a)).toFinset ∧
        pending B u' R' bs (xs.drop b) = pending B u' R' bs (ys.drop b) := by
      obtain ⟨x1,x2,x3⟩ := pieces nx (show a ≤ b from min_le_left _ _)
        (tags_subset B u' R' bs (xs.drop b))
      obtain ⟨y1,y2,y3⟩ := pieces ny (show a ≤ b from min_le_left _ _)
        (tags_subset B u' R' bs (ys.drop b))
      rw [head, heq] at x1 x2 x3
      exact ⟨x1.trans y1.symm, x2.trans y2.symm,
        ih (List.Pairwise.drop nx) (List.Pairwise.drop ny) he tail (x3.trans y3.symm)⟩
    by_cases h : b ≤ u
    · rw [if_pos h, if_pos h] at bits
      obtain ⟨_, _, recEq⟩ := step (u-b) R (by omega) bits
      obtain ⟨hhh, hrest⟩ := List.cons.inj recEq
      rw [List.drop_drop, List.drop_drop, Nat.add_sub_of_le h] at hrest
      unfold pending
      rw [schedule, if_pos h, combine h, combine (xs := ys) h, head, hhh, hrest]
    · rw [if_neg h, if_neg h] at bits
      let t := fetch B (b-u) R
      have ht : b-u ≤ t := by unfold t fetch; split <;> omega
      have hr : t ≤ R := by unfold t fetch; split <;> omega
      obtain ⟨h1,h2,recEq⟩ := step (t-(b-u)) (R-t) (by omega) bits
      have hu : a = u := min_eq_right (by omega)
      rw [hu] at h1 h2
      obtain ⟨hhh,hrest⟩ := List.cons.inj recEq
      rw [List.drop_drop, List.drop_drop, show b + (t-(b-u)) = u+t by omega] at hrest
      unfold pending
      rw [schedule, if_neg h, cut, cut]
      change _ :: ((xs.drop u).take t).toFinset :: _ =
        _ :: ((ys.drop u).take t).toFinset :: _
      rw [combine ht, combine (xs := ys.drop u) ht]
      simp only [List.drop_drop, show u + (b-u) = b by omega]
      rw [h1, h2, hhh]
      exact congrArg (List.cons _) (congrArg (List.cons _) hrest)

end Dag.Buffer

namespace Dag.Buffer
open Finset Real
variable {V : Type*} [DecidableEq V]

/-- In the order specification the first u labels are the current buffer.
The next committed batch has size t and only its first a labels are delivered. -/
def serve (B : ℕ) : ℕ → ℕ → List ℕ → List V → List (Finset V)
  | _, _, [], _ => []
  | u, R, b :: bs, xs =>
    if b ≤ u then
      ((xs.take u).take b).toFinset :: serve B (u-b) R bs (xs.drop b)
    else
      let a := b - u
      let t := fetch B a R
      ((xs.take u).toFinset ∪ (((xs.drop u).take t).take a).toFinset) ::
        serve B (t-a) (R-t) bs (xs.drop b)

theorem serve_eq (B u R : ℕ) (bs : List ℕ) (xs : List V) :
    serve B u R bs xs = cut bs xs := by
  induction bs generalizing u R xs with
  | nil => rfl
  | cons b bs ih =>
    rw [serve, cut]
    split
    · rename_i h
      rw [List.take_take, min_eq_left h, ih]
    · rename_i h
      have lt : b-u ≤ fetch B (b-u) R := by unfold fetch; split <;> omega
      simp only [List.take_take, min_eq_left lt, ih]
      rw [← List.toFinset_append, ← List.take_add, Nat.add_sub_of_le (by omega : u ≤ b)]

variable [Fintype V] {E : Graph V} {bs : List ℕ}

theorem split_count (E : Graph V) (B : ℕ) (hc : Composition (Fintype.card V) bs) :
    M E (schedule B 0 (Fintype.card V) bs) ≤ M E bs * 2 ^ Fintype.card V := by
  classical
  let n := Fintype.card V
  let internal := schedule B 0 n bs
  have ex : ∀ t ∈ tables E internal, ∃ xs, Extension E xs ∧ cut internal xs = t :=
    fun _ ht => mem_tables.mp ht
  choose! rep hr he using ex
  let enc := fun t => (cut bs (rep t), tags B 0 n bs (rep t))
  have maps : Set.MapsTo enc (↑(tables E internal))
      (↑(tables E bs ×ˢ (univ : Finset V).powerset)) :=
    fun t ht => mem_product.mpr ⟨mem_tables.mpr ⟨rep t, hr t ht, rfl⟩,
      mem_powerset.mpr (subset_univ _)⟩
  have inj : Set.InjOn enc (↑(tables E internal)) := by
    intro t ht s hs eq
    obtain ⟨h1, h2⟩ := Prod.mk.inj eq
    have hh := decode (hr t ht).nodup (hr s hs).nodup
      (show bs.sum = 0 + n by simpa [n] using hc.2) h1 h2
    have hh' : cut internal (rep t) = cut internal (rep s) := by
      simpa only [List.drop_zero] using (List.cons.inj hh).2
    exact (he t ht).symm.trans (hh'.trans (he s hs))
  have h := card_le_card_of_injOn enc maps inj
  rw [card_product, card_powerset, card_univ] at h
  exact h

theorem split_log (ha : Acyclic E) (B : ℕ) (hc : Composition (Fintype.card V) bs) :
    L E (schedule B 0 (Fintype.card V) bs) ≤ L E bs + Fintype.card V := by
  have mp := M_pos ha bs
  have hm := M_pos ha (schedule B 0 (Fintype.card V) bs)
  have cnt := Nat.cast_le (α := ℝ) |>.mpr (split_count E B hc)
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hm) cnt
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, logb_mul (by positivity) (by positivity),
    logb_pow, show logb 2 2 = 1 from div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at h
  exact h

theorem buffered_online {xs : List V} (h : Extension E xs) (ask : Request V)
    {B : ℕ} (hB : 0 < B) (hn : B ≤ Fintype.card V) :
    let bs := requests ask [] xs
    let large := schedule B 0 (Fintype.card V) bs
    Composition (Fintype.card V) large ∧ (∀ a ∈ large, B ≤ a) ∧
    Exact (fun x => xs.idxOf x) univ bs (serve B 0 (Fintype.card V) bs xs) ∧
    L E large ≤ L E bs + Fintype.card V := by
  obtain ⟨hc, hcorrect, _⟩ := adaptive_correct h ask
  obtain ⟨hs,ht⟩ := schedule_spec hB (requests ask [] xs) 0 (Fintype.card V)
    (by simpa using hc.2) (.inr hn)
  exact ⟨⟨fun x hx => lt_of_lt_of_le hB (ht _ hx), hs⟩, ht,
    (by rw [serve_eq]; exact hcorrect), split_log ((acyclic_iff_extension _).mpr ⟨_,h⟩) B hc⟩

end Dag.Buffer
