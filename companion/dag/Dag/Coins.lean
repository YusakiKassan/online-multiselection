import Dag.Mean
import Mathlib.Data.Fintype.BigOperators

/-! The product of finitely many uniform B-way draws. Exactly one outcome
selects a cluster. No draws outside the active pool are needed. -/
namespace Dag.Compression.Coins
open Finset
open scoped Classical
noncomputable section

abbrev Tape (pool : Finset ℕ) (B : ℕ) := ↥pool → Fin B

def law (pool : Finset ℕ) (B : ℕ) [NeZero B] : Law (Tape pool B) where
  weight _ := 1 / (Fintype.card (Tape pool B) : ℝ)
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)).ne'

variable {pool : Finset ℕ} {B : ℕ} [NeZero B]

def draw (w : Tape pool B) (i : ℕ) :=
  if hi : i ∈ pool then decide (w ⟨i,hi⟩ = 0) else false

theorem missing (s : Finset ℕ) (hs : s ⊆ pool) :
    (∑ w : Tape pool B, if miss (draw w) s then (law pool B).weight w else 0) =
      (1 - 1/(B:ℝ))^s.card := by
  let choices := fun x : ↥pool =>
    if x.val ∈ s then (univ : Finset (Fin B)).erase 0 else univ
  let ok := Fintype.piFinset (δ := fun _ : ↥pool => Fin B) choices
  have event : (univ.filter fun w : Tape pool B => miss (draw w) s) = ok := by
    ext w
    simp only [mem_filter, mem_univ, true_and, ok, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases he : i.val ∈ s
      · have hn := h i.val he
        simpa [choices,he,draw,i.property] using hn
      · simp [choices,he]
    · intro h i hi
      have val := h ⟨i,hs hi⟩
      simpa [draw,hs hi,choices,hi] using val
  let marked := univ.filter fun x : ↥pool => x.val ∈ s
  have card : marked.card = s.card := by
    rw [← card_image_of_injective marked Subtype.val_injective]
    apply congrArg Finset.card
    ext i
    exact ⟨fun hi => by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hx).2,
      fun hi => mem_image.mpr ⟨⟨i,hs hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  have bp : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have bn : (B:ℝ) ≠ 0 := by positivity
  rw [← sum_filter,event]
  change (∑ _ ∈ ok, 1 / (Fintype.card (Tape pool B) : ℝ)) = _
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  unfold ok Tape
  rw [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,Nat.cast_prod,
    ← prod_div_distrib,← card,← prod_const]
  unfold marked
  rw [prod_filter]
  apply prod_congr rfl
  intro x _
  by_cases e : x.val ∈ s
  · simp only [choices,if_pos e,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,Nat.cast_sub bp,Nat.cast_one]
    field_simp
  · simp [choices,e,bn]

theorem weighted (f : ℕ → ℝ) :
    (law pool B).mean (fun w => ∑ i ∈ pool, if draw w i then f i else 0) =
      (∑ i ∈ pool, f i) / B := by
  rw [Law.series _ _ (fun i w => if draw w i then f i else 0),sum_div]
  apply sum_congr rfl
  intro i hi
  have miss' := missing (B := B) {i} (singleton_subset_iff.mpr hi)
  rw [card_singleton, pow_one] at miss'
  let μ := law pool B
  have eq (w : Tape pool B) : μ.weight w * (if draw w i then f i else 0) =
      μ.weight w * f i - (if miss (draw w) {i} then μ.weight w else 0) * f i := by
    cases h : draw w i <;> simp [miss,h]
  change (∑ w, μ.weight w * (if draw w i then f i else 0)) = _
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, μ.total, miss']
  ring

theorem sampled_count :
    (law pool B).mean (fun w => ((pool.filter (fun i => draw w i)).card : ℝ)) =
      pool.card / (B:ℝ) := by simpa using weighted (pool := pool) (B := B) (fun _ => 1)

theorem loss_mean {V R : Type*} [Fintype R] {rank : V → ℕ} {t : ℕ}
    (N : Neighbours) (inside : ∀ a ∈ N.active, (range (N.degree a)).image (N.nbr a) ⊆ pool)
    (H : Tape pool B → List (V × V)) (run : ∀ w, Merges R rank (H w))
    (choice : ∀ w, Choice (run w) t N (draw w)) :
    (law pool B).mean (fun w => ((run w).losses t).card) ≤ N.active.card * ((B:ℝ)-1) :=
  expected_losses (law pool B) H run draw choice
    (by exact_mod_cast (show 1 ≤ B from Nat.pos_of_ne_zero (NeZero.ne B)))
    (fun a ha s hs => missing s (hs.trans (inside a ha)))
end
end Dag.Compression.Coins
