import Dag.Alternating
import Dag.Expectation

/-! Appendix A. One sampling step, conditional on the previous history. -/
namespace Dag.Compression
open Finset
noncomputable section

/-- Indexed by cluster identity, including distinct identities with equal keys. -/
structure Neighbours where
  active : Finset ℕ
  degree : ℕ → ℕ
  nbr : ℕ → ℕ → ℕ
  unique : ∀ a ∈ active, Set.InjOn (nbr a) ↑(range (degree a))

def pair (b : Bool) (a x : ℕ) : Node :=
  if b then (some x,some a) else (some a,some x)

def prefer (b : Bool) (x y : ℕ) := if b then y ≤ x else x ≤ y

theorem prefer_trans {b x y z} (h : prefer b x y) (k : prefer b y z) :
    prefer b x z := by
  cases b
  · exact le_trans h k
  · exact le_trans k h

variable {V R : Type*} {rank : V → ℕ} {ps : List (V × V)} {t : ℕ}
  {F : Merges R rank ps} {N : Neighbours} {sample : ℕ → Bool}

/-- A sampled valid neighbor guarantees a parent at least as good as that
neighbor, in the direction of the step. -/
structure Choice (F : Merges R rank ps) (t : ℕ) (N : Neighbours) (sample : ℕ → Bool) : Prop where
  covers : ∀ r, F.valid t r → ∃ a ∈ N.active, ∃ j < N.degree a,
    F.node t r = pair (direction t) a (N.nbr a j)
  sorted : ∀ a ∈ N.active, ∀ i j, i ≤ j → j < N.degree a →
    prefer (direction t) (rank (F.key t (!direction t) (N.nbr a i)))
      (rank (F.key t (!direction t) (N.nbr a j)))
  best : ∀ a ∈ N.active, ∀ i < N.degree a, sample (N.nbr a i) = true →
    ∃ p, F.parent t (direction t) a = some p ∧
      prefer (direction t) (rank (F.key (t+1) (direction t) p))
        (rank (F.key t (!direction t) (N.nbr a i)))

theorem survive {a x p : ℕ} {r : R} (atPair : F.node t r = pair (direction t) a x)
    (parent : F.parent t (direction t) a = some p)
    (ok : prefer (direction t) (rank (F.key (t+1) (direction t) p))
        (rank (F.key t (!direction t) x))) : F.valid (t+1) r := by
  have fixed := F.fixed t (!direction t) x (by simp)
  cases h : direction t <;> simp only [h, pair, prefer, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Merges.node] at atPair parent ok fixed
  · obtain ⟨ha,hx⟩ := Prod.mk.inj atPair
    refine ⟨p,x,?_,?_⟩
    · simp [Merges.node,F.evolve,ha,hx,parent,fixed.1]
    · rwa [fixed.2]
  · obtain ⟨hx,ha⟩ := Prod.mk.inj atPair
    refine ⟨x,p,?_,?_⟩
    · simp [Merges.node,F.evolve,ha,hx,parent,fixed.1]
    · rwa [fixed.2]

def prefixIds (N : Neighbours) (a j : ℕ) := (range (j+1)).image (N.nbr a)
def miss (sample : ℕ → Bool) (s : Finset ℕ) := ∀ x ∈ s, sample x ≠ true

theorem Choice.before (h : Choice F t N sample) {r : R} (loss : F.loss t r)
    {a j : ℕ} (ha : a ∈ N.active) (hj : j < N.degree a)
    (old : F.node t r = pair (direction t) a (N.nbr a j)) :
    miss sample (prefixIds N a j) := by
  intro x hx hit
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have ij := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨p,hp,ok⟩ := h.best a ha i (by omega) hit
  exact loss.2 (survive old hp (prefer_trans ok (h.sorted a ha i j ij hj)))

open scoped Classical in
def misses (N : Neighbours) (sample : ℕ → Bool) (a : ℕ) :=
  (range (N.degree a)).filter fun j => miss sample (prefixIds N a j)

theorem Choice.loss_bound [Fintype R] (h : Choice F t N sample) :
    (F.losses t).card ≤ ∑ a ∈ N.active, (misses N sample a).card := by
  classical
  let f := fun a => (misses N sample a).image (fun j => pair (direction t) a (N.nbr a j))
  have sub : F.losses t ⊆ N.active.biUnion f := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    have hl : F.loss t r := (mem_filter.mp hr).2
    obtain ⟨a,ha,j,hj,eq⟩ := h.covers r hl.1
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr hj,h.before hl ha hj eq⟩,eq.symm⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

private theorem geometric {B : ℝ} (hb : 1 ≤ B) (n : ℕ) :
    ∑ j ∈ range n, (1 - 1/B)^(j+1) ≤ B-1 := by
  let q := 1 - 1/B
  have bp : 0 < B := by linarith
  have qp : 0 ≤ q := sub_nonneg.mpr ((div_le_one bp).mpr hb)
  have eq : q * B = B-1 := by unfold q; field_simp
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [sum_range_succ']
    change (∑ j ∈ range n, q^(j+1+1)) + q^1 ≤ _
    simp only [pow_succ _ (_ + 1), ← sum_mul, pow_one]
    change ∑ j ∈ range n, q^(j+1) ≤ B-1 at ih
    linarith [mul_le_mul_of_nonneg_right ih qp]

variable {Ω : Type*} [Fintype Ω]

/- The finite law may already be conditioned on any fixed history.
Only the joint probability of missing distinct cluster identities is used. -/
open scoped Classical in
theorem expected_losses [Fintype R] (μ : Law Ω) (H : Ω → List (V × V))
    (run : ∀ w, Merges R rank (H w)) (draw : Ω → ℕ → Bool)
    (choice : ∀ w, Choice (run w) t N (draw w))
    {B : ℝ} (hb : 1 ≤ B)
    (fresh : ∀ a ∈ N.active, ∀ s ⊆ (range (N.degree a)).image (N.nbr a), (∑ w, if miss (draw w) s then μ.weight w else 0)
      = (1 - 1/B)^s.card) :
    μ.mean (fun w => ((run w).losses t).card) ≤ N.active.card * (B-1) := by
  classical
  unfold Law.mean
  calc
    _ ≤ ∑ w, μ.weight w * ∑ a ∈ N.active, ((misses N (draw w) a).card : ℝ) := by
      apply sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg w)
      have z := Nat.cast_le (α := ℝ) |>.mpr (choice w).loss_bound
      rw [Nat.cast_sum] at z
      exact z
    _ = ∑ a ∈ N.active, ∑ j ∈ range (N.degree a), (1-1/B)^(j+1) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      simp only [misses, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have sub : prefixIds N a j ⊆ (range (N.degree a)).image (N.nbr a) :=
        image_mono _ (range_mono (mem_range.mp hj))
      rw [fresh a ha _ sub,prefixIds,card_image_of_injOn,card_range]
      exact (N.unique a ha).mono (by
        intro i hi
        exact mem_range.mpr ((mem_range.mp hi).trans_le (mem_range.mp hj)))
    _ ≤ _ := by
      simpa using (sum_le_card_nsmul N.active (fun a =>
        ∑ j ∈ range (N.degree a), (1-1/B)^(j+1)) (B-1) (fun a _ => geometric hb _))
end
end Dag.Compression
