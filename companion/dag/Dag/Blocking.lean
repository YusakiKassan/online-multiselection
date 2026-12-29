import Dag.Coins

/-! First sampled valid neighbor, grouping by identity and splitting each
group into blocks indexed by the quotient of its position. -/
namespace Dag.Compression
open Finset
noncomputable section
namespace Neighbours
variable (N : Neighbours) (draw : ℕ → Bool)

def hits (a : ℕ) := (range (N.degree a)).filter fun i => draw (N.nbr a i)
def first (a : ℕ) : Option ℕ :=
  if h : (N.hits draw a).Nonempty then some (N.nbr a ((N.hits draw a).min' h)) else none
def group (b : ℕ) := N.active.filter fun a => N.first draw a = some b
def index (b a : ℕ) := ((N.group draw b).sort (· ≤ ·)).idxOf a
def parent (B a : ℕ) := (N.first draw a).map fun b => Nat.pair b (N.index draw b a / B)
def parents (B : ℕ) (pool : Finset ℕ) :=
  pool.biUnion fun b => (range (blocks B (N.group draw b).card)).image (Nat.pair b)

theorem retired (B a : ℕ) : N.parent draw B a = none ↔
    ∀ i < N.degree a, draw (N.nbr a i) ≠ true := by
  unfold parent first
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact iff_of_false (by simp) (fun e => e i (mem_range.mp h) h')
  · rename_i he
    exact iff_of_true rfl (fun i hi hit => he ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,hit⟩⟩)

theorem first_le {a i : ℕ} (hi : i < N.degree a) (hit : draw (N.nbr a i) = true) :
    ∃ j ≤ i, N.first draw a = some (N.nbr a j) := by
  have h : i ∈ N.hits draw a := mem_filter.mpr ⟨mem_range.mpr hi,hit⟩
  exact ⟨_,min'_le _ i h,by rw [first,dif_pos (show (N.hits draw a).Nonempty from ⟨_,h⟩)]⟩

theorem grouping : (Set.univ : Set ℕ).PairwiseDisjoint (N.group draw) := by
  intro b _ c _ ne
  exact disjoint_left.mpr fun _ h k => ne (Option.some.inj
    ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))

theorem parent_count (B : ℕ) (pool : Finset ℕ) :
    (N.parents draw B pool).card * B ≤ N.active.card + pool.card * B := by
  have split := blocks_bound N.active pool (N.group draw)
    (fun _ _ => filter_subset _ _) (fun _ _ _ _ ne => N.grouping draw (Set.mem_univ _)
      (Set.mem_univ _) ne) B
  apply le_trans _ split
  apply Nat.mul_le_mul_right
  apply card_biUnion_le.trans
  exact sum_le_sum fun _ _ => card_image_le.trans (card_range _).le

theorem valid_parent {a p B : ℕ} (hb : 0 < B) (ha : a ∈ N.active)
    (hp : N.parent draw B a = some p) :
    ∃ b, draw b = true ∧ a ∈ N.group draw b ∧ p = Nat.pair b (N.index draw b a / B) ∧
      N.index draw b a / B < blocks B (N.group draw b).card := by
  unfold parent first at hp
  split at hp
  · rename_i h
    let j := (N.hits draw a).min' h
    let b := N.nbr a j
    have ha' : a ∈ N.group draw b := mem_filter.mpr ⟨ha,by rw [first,dif_pos h]⟩
    refine ⟨b,(mem_filter.mp (min'_mem _ h)).2,ha',(Option.some.inj hp).symm,?_⟩
    have hi : N.index draw b a < (N.group draw b).card := by
      simpa [index] using List.idxOf_lt_length_iff.mpr (show a ∈
        (N.group draw b).sort (· ≤ ·) from (mem_sort _).mpr ha')
    unfold blocks
    rw [Nat.lt_div_iff_mul_lt hb]
    have h₁ := Nat.div_mul_le_self (N.index draw b a) B
    omega
  · simp at hp

theorem arity {p B : ℕ} (hb : 0 < B) :
    (N.active.filter fun a => N.parent draw B a = some p).card ≤ B := by
  let f := fun a => N.index draw (Nat.unpair p).1 a
  have spec (a) (ha : a ∈ N.active.filter fun a => N.parent draw B a = some p) :
      a ∈ N.group draw (Nat.unpair p).1 ∧ f a / B = (Nat.unpair p).2 := by
    obtain ⟨b,_,h,e,_⟩ := N.valid_parent draw hb (mem_filter.mp ha).1 (mem_filter.mp ha).2
    simp only [f,e,Nat.unpair_pair,h,true_and]
  apply le_trans _ (card_range B).le
  apply card_le_card_of_injOn (fun a => f a % B) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hb))
  intro a ha c hc eq
  change f a % B = f c % B at eq
  have div := (spec a ha).2.trans (spec c hc).2.symm
  have same : f a = f c := by
    have h1 := Nat.div_add_mod (f a) B
    rw [div,eq] at h1
    exact h1.symm.trans (Nat.div_add_mod (f c) B)
  let l := (N.group draw (Nat.unpair p).1).sort (· ≤ ·)
  have ix (x) (hx : x ∈ N.active.filter fun a => N.parent draw B a = some p) :
      l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr ((mem_sort _).mpr (spec x hx).1)
  change l.idxOf a = l.idxOf c at same
  have hv : l[l.idxOf a]'(ix a ha) = l[l.idxOf c]'(ix c hc) := by simp only [same]
  simpa only [List.getElem_idxOf (ix a ha),List.getElem_idxOf (ix c hc)] using hv

end Neighbours

variable {R V : Type*} {rank : V → ℕ} {ps : List (V × V)}
/-- Tie the concrete grouping rule to the two directions of the path model. -/
theorem choice_of_blocks (F : Merges R rank ps) (t B : ℕ) (N : Neighbours)
    (draw : ℕ → Bool)
    (cover : ∀ r, F.valid t r → ∃ a ∈ N.active, ∃ j < N.degree a,
      F.node t r = pair (direction t) a (N.nbr a j))
    (sorted : ∀ a ∈ N.active, ∀ i j, i ≤ j → j < N.degree a →
      prefer (direction t) (rank (F.key t (!direction t) (N.nbr a i)))
        (rank (F.key t (!direction t) (N.nbr a j))))
    (parent : ∀ a ∈ N.active, F.parent t (direction t) a = N.parent draw B a)
    (rep : ∀ b k, F.key (t+1) (direction t) (Nat.pair b k) = F.key t (!direction t) b) :
    Choice F t N draw := by
  refine ⟨cover,sorted,?_⟩
  intro a ha i hi hit
  obtain ⟨j,hj,e⟩ := N.first_le draw hi hit
  rw [parent a ha,Neighbours.parent,e,Option.map_some]
  exact ⟨_,rfl,by rw [rep]; exact sorted a ha j i hj hi⟩
end
end Dag.Compression

namespace Dag.Compression
open Finset
noncomputable section
variable {B : ℕ} [NeZero B] {pool : Finset ℕ}

def newCount (N : Neighbours) (w : Coins.Tape pool B) :=
  ((N.parents (Coins.draw w) B (pool.filter (fun i => Coins.draw w i))).card : ℝ)

theorem child_in_new_block (N : Neighbours) (w : Coins.Tape pool B) {a p : ℕ}
    (ha : a ∈ N.active) (hp : N.parent (Coins.draw w) B a = some p) :
    p ∈ N.parents (Coins.draw w) B (pool.filter (fun i => Coins.draw w i)) := by
  obtain ⟨b,hit,_,e,h⟩ := N.valid_parent (Coins.draw w) (Nat.pos_of_ne_zero (NeZero.ne B)) ha hp
  have hb : b ∈ pool := by
    by_contra hn
    simp [Coins.draw,hn] at hit
  exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hit⟩,mem_image.mpr ⟨_,mem_range.mpr h,e.symm⟩⟩

theorem mean_new_blocks (N : Neighbours) :
    (Coins.law pool B).mean (newCount N) * B ≤ (N.active.card:ℝ) + pool.card := by
  let μ := Coins.law pool B
  let S := fun w : Coins.Tape pool B => ((pool.filter (fun i => Coins.draw w i)).card : ℝ)
  have h := μ.mono (f := fun w => B * newCount N w)
    (g := fun w => N.active.card + B * S w) (by
      intro w
      dsimp [S,newCount]
      rw [mul_comm (B:ℝ),mul_comm (B:ℝ)]
      exact_mod_cast N.parent_count (Coins.draw w) B (pool.filter (fun i => Coins.draw w i)))
  rw [Law.scale,Law.add,Law.const,Law.scale] at h
  have eq : μ.mean S = pool.card / (B:ℝ) := Coins.sampled_count
  rw [eq,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne B)] at h
  rw [mul_comm]
  exact h
end
end Dag.Compression
