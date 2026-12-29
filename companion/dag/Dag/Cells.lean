import Dag.TailSum

/-! Maximal stopping cells and packing sparse groups on a finite laminar grid. -/
namespace Dag.Scale
open Finset Real
noncomputable section

structure Grid (X : Type*) [DecidableEq X] where
  axis : Finset X
  cells : Finset (Finset X)
  inside : ∀ I ∈ cells, I ⊆ axis
  single : ∀ x ∈ axis, {x} ∈ cells
  height : Finset X → ℕ
  nested : ∀ I ∈ cells, ∀ J ∈ cells, ¬ Disjoint I J →
    height I ≤ height J → I ⊆ J
  parent : ∀ I ∈ cells, I ≠ axis → ∃ P ∈ cells, I ⊂ P ∧ P.card ≤ 2*I.card ∧
    ∀ J ∈ cells, I ⊂ J → P ⊆ J
  T : Finset X
  cell : X → Finset X
  bin : X → ℕ
  assigned : ∀ x ∈ T, cell x ∈ cells ∧ x ∈ cell x

variable {X : Type*} [DecidableEq X]
namespace Grid
variable (g : Grid X)

def group (J : Finset X) (v : ℕ) :=
  g.T.filter fun x => g.cell x = J ∧ g.bin x = v

def delta (x : X) :=
  logb 2 ((g.cell x).card / ((g.group (g.cell x) (g.bin x)).card : ℝ))

def live (m : ℕ) := g.T.filter fun x => g.bin x < m
def above (m : ℕ) (I : Finset X) :=
  (g.live m).filter fun x => x ∈ I ∧ I ⊆ g.cell x
def below (m : ℕ) (I : Finset X) :=
  (g.live m).filter fun x => x ∈ I ∧ g.height (g.cell x) + 4*m ≤ g.height I

def hits (m : ℕ) (ε : ℝ) :=
  g.cells.filter fun I => ε * I.card ≤ (g.above m I).card

def stops (m : ℕ) (ε : ℝ) :=
  (g.hits m ε).filter fun I => ∀ J ∈ g.hits m ε, ¬ I ⊂ J

theorem sub_axis : g.T ⊆ g.axis :=
  fun x hx => g.inside _ (g.assigned x hx).1 (g.assigned x hx).2

theorem cover {m : ℕ} {ε : ℝ} (he : ε ≤ 1) {x : X} (hx : x ∈ g.live m) :
    ∃ I ∈ g.stops m ε, x ∈ I := by
  have ht := (mem_filter.mp hx).1
  have hs : x ∈ g.above m {x} :=
    mem_filter.mpr ⟨hx, mem_singleton_self _, singleton_subset_iff.mpr (g.assigned x ht).2⟩
  have hit : {x} ∈ g.hits m ε := by
    refine mem_filter.mpr ⟨g.single x (g.sub_axis ht), ?_⟩
    rw [card_singleton, Nat.cast_one, mul_one]
    exact he.trans (by exact_mod_cast (show 1 ≤ _ from card_pos.mpr ⟨x, hs⟩))
  obtain ⟨I,hi,hmax⟩ := exists_max_image ((g.hits m ε).filter (x ∈ ·)) card
    ⟨{x}, mem_filter.mpr ⟨hit, mem_singleton_self _⟩⟩
  obtain ⟨hi', hxi⟩ := mem_filter.mp hi
  refine ⟨I, mem_filter.mpr ⟨hi', ?_⟩, hxi⟩
  exact fun J hJ hij => (card_lt_card hij).not_ge
    (hmax J (mem_filter.mpr ⟨hJ,hij.1 hxi⟩))

theorem disjoint (m : ℕ) (ε : ℝ) : (↑(g.stops m ε) : Set (Finset X)).PairwiseDisjoint id := by
  intro I hi J hj ne
  obtain ⟨hi', mi⟩ := mem_filter.mp hi
  obtain ⟨hj', mj⟩ := mem_filter.mp hj
  have i := (mem_filter.mp hi').1
  have j := (mem_filter.mp hj').1
  change Disjoint I J
  by_contra hd
  rcases le_total (g.height I) (g.height J) with h | h
  · exact mi J hj' (ssubset_of_subset_of_ne (g.nested I i J j hd h) ne)
  · exact mj I hi' (ssubset_of_subset_of_ne (g.nested J j I i (fun d => hd d.symm) h) ne.symm)

theorem packing {s : Finset (Finset X)} {U : Finset X}
    (hd : (↑s : Set (Finset X)).PairwiseDisjoint id) (hs : ∀ I ∈ s, I ⊆ U) :
    ∑ I ∈ s, (I.card : ℝ) ≤ U.card := by
  have h : s.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨I,hi,hx'⟩ := mem_biUnion.mp hx
    exact hs I hi hx'
  have hc := card_le_card h
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

theorem ancestors {m : ℕ} {ε : ℝ} (ep : 0 < ε) {I : Finset X} (hi : I ∈ g.stops m ε) :
    (((g.live m).filter fun x => x ∈ I ∧ I ⊂ g.cell x).card : ℝ) ≤ 2*ε*I.card := by
  obtain ⟨hh, hmax⟩ := mem_filter.mp hi
  let s := (g.live m).filter fun x => x ∈ I ∧ I ⊂ g.cell x
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · change (s.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hl,_,hlt⟩ := mem_filter.mp hx
  have hcell := (g.assigned x (mem_filter.mp hl).1).1
  have hne : I ≠ g.axis := fun eq => hlt.2 (eq.symm ▸ g.inside _ hcell)
  obtain ⟨P,hP,hIP,hsize,hpar⟩ := g.parent I (mem_filter.mp hh).1 hne
  have low : ((g.above m P).card : ℝ) < ε * P.card :=
    lt_of_not_ge fun h => hmax P (mem_filter.mpr ⟨hP,h⟩) hIP
  have sub : s ⊆ g.above m P := by
    intro y hy
    obtain ⟨hy',hyi,hlt'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',hIP.1 hyi,
      hpar _ (g.assigned y (mem_filter.mp hy').1).1 hlt'⟩
  have sz : (P.card : ℝ) ≤ 2 * I.card := by exact_mod_cast hsize
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  linarith [mul_le_mul_of_nonneg_left sz ep.le]

/-- At one height and one bin, charge each occupied cell only once. -/
theorem layer (s : Finset X) (I : Finset X) (d v : ℕ) (ρ : ℝ) (hp : 0 ≤ ρ)
    (hs : ∀ x ∈ s, x ∈ g.T ∧ g.cell x ⊆ I ∧ g.height (g.cell x) = d ∧ g.bin x = v ∧
      ((g.group (g.cell x) v).card : ℝ) ≤ ρ * (g.cell x).card) :
    (s.card : ℝ) ≤ ρ * I.card := by
  let C := s.image g.cell
  have pack : ∑ J ∈ C, (J.card : ℝ) ≤ I.card := by
    apply packing
    · intro J hj K hk ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      have xj := (g.assigned _ (hs x hx).1).1
      have yk := (g.assigned _ (hs y hy).1).1
      have eq := (hs x hx).2.2.1.trans (hs y hy).2.2.1.symm
      change Disjoint (g.cell x) (g.cell y)
      by_contra h
      exact ne (Subset.antisymm (g.nested _ xj _ yk h eq.le)
        (g.nested _ yk _ xj (fun p => h p.symm) eq.ge))
    · intro J hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact (hs x hx).2.1
  have maps : Set.MapsTo g.cell (↑s) (↑C) := fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left pack hp)
  rw [mul_sum]
  refine sum_le_sum fun J hj => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  apply le_trans _ (hs x hx).2.2.2.2
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy', he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(hs y hy').1, he, (hs y hy').2.2.2.1⟩

theorem sparse (s : Finset X) (I : Finset X) (k : ℕ) (ρ : ℝ) (hp : 0 ≤ ρ)
    (hs : ∀ x ∈ s, x ∈ g.T ∧ g.cell x ⊆ I ∧
      g.height (g.cell x) ≤ g.height I ∧ g.height I < g.height (g.cell x) + k ∧
      g.bin x < k ∧ ((g.group (g.cell x) (g.bin x)).card : ℝ) ≤ ρ * (g.cell x).card) :
    (s.card : ℝ) ≤ k^2 * (ρ * I.card) := by
  let f := fun x => (g.height I - g.height (g.cell x), g.bin x)
  have map : Set.MapsTo f (↑s) (↑(range k ×ˢ range k)) := by
    intro x hx
    obtain ⟨_,_,_,ha,hb,_⟩ := hs x hx
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega),mem_range.mpr hb⟩
  rw [card_eq_sum_card_fiberwise map, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ range k ×ˢ range k, ρ * I.card := by
      refine sum_le_sum fun ⟨d,v⟩ _ => g.layer _ I (g.height I - d) v ρ hp ?_
      intro x hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      obtain ⟨ht,hi,hg,_,_,hc⟩ := hs x hx'
      obtain ⟨hd,hv⟩ := Prod.mk.inj he
      exact ⟨ht,hi,by omega,hv, hv ▸ hc⟩
    _ = _ := by simp [card_product, pow_two]
end Grid
end
end Dag.Scale
