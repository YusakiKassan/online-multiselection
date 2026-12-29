import Dag.Prices

/-! Padding and the complete dyadic grid on zero-based ranks. -/
namespace Dag.Scale.Dyadic
open Finset Grid
noncomputable section

def base (t i : ℕ) := i / 2^t * 2^t
def block (t i : ℕ) := Ico (base t i) (base t i + 2^t)
def cells (l : ℕ) := ((range (l+1)) ×ˢ (range (2^l))).image fun p => block p.1 p.2
def ht (I : Finset ℕ) := I.card.log2
def start (I : Finset ℕ) := if h : I.Nonempty then I.min' h else 0

theorem within {t i x : ℕ} : x ∈ block t i ↔ x / 2^t = i / 2^t := by
  have h : 0 < 2^t := by positivity
  simp only [block,base,mem_Ico,← Nat.le_div_iff_mul_le h,
    ← Nat.succ_mul,← Nat.div_lt_iff_lt_mul h]
  omega

theorem center (t i : ℕ) : i ∈ block t i := within.mpr rfl

theorem size (t i : ℕ) : (block t i).card = 2^t := by simp [block,Nat.card_Ico]
theorem level (t i : ℕ) : ht (block t i) = t := by rw [ht,size,Nat.log2_two_pow]

theorem start_eq (t i : ℕ) : start (block t i) = base t i := by
  have h : (block t i).Nonempty := ⟨i,center t i⟩
  rw [start,dif_pos h]
  exact le_antisymm (min'_le _ _ (mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (by positivity)⟩))
    (mem_Ico.mp (min'_mem _ h)).1

theorem belongs {l t i : ℕ} (h : t ≤ l) (hi : i < 2^l) : block t i ∈ cells l :=
  mem_image.mpr ⟨(t,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hi⟩,rfl⟩

theorem describe {l I} (hi : I ∈ cells l) :
    ∃ t i, t ≤ l ∧ i < 2^l ∧ I = block t i := by
  obtain ⟨⟨t,i⟩,h,rfl⟩ := mem_image.mp hi
  simp only [mem_product,mem_range] at h
  exact ⟨t,i,Nat.le_of_lt_succ h.1,h.2,rfl⟩

theorem contains {t u i j x : ℕ} (h : t ≤ u) (hx : x ∈ block t i) (hy : x ∈ block u j) :
    block t i ⊆ block u j := by
  intro a ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [within,← within.mp hy,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    within.mp ha,within.mp hx]

theorem inside {l I} (hi : I ∈ cells l) : I ⊆ range (2^l) := by
  obtain ⟨t,i,h,hl,rfl⟩ := describe hi
  have sub := contains h (center t i) (center l i)
  simpa [block,base,Nat.div_eq_of_lt hl] using sub

theorem nested {l I J} (hi : I ∈ cells l) (hj : J ∈ cells l)
    (meet : ¬ Disjoint I J) (h : ht I ≤ ht J) : I ⊆ J := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp meet
  obtain ⟨t,i,_,_,rfl⟩ := describe hi
  obtain ⟨u,j,_,_,rfl⟩ := describe hj
  rw [level,level] at h
  exact contains h hx hy

theorem parent {l I} (hi : I ∈ cells l) (ne : I ≠ range (2^l)) :
    ∃ P ∈ cells l, I ⊂ P ∧ P.card ≤ 2*I.card ∧ ∀ J ∈ cells l, I ⊂ J → P ⊆ J := by
  obtain ⟨t,i,h,hl,rfl⟩ := describe hi
  have low : t < l := lt_of_le_of_ne h (by
    intro eq
    apply ne
    simp [eq,block,base,Nat.div_eq_of_lt hl])
  have up := contains (Nat.le_succ t) (center t i) (center (t+1) i)
  refine ⟨_,belongs low hl,ssubset_of_subset_of_ne up ?_,?_,?_⟩
  · exact fun e => Nat.succ_ne_self t (by simpa only [level] using congrArg ht e.symm)
  · simp [size,pow_succ,mul_comm]
  intro J hj hJ
  apply nested (belongs low hl) hj (fun dis =>
    disjoint_left.mp dis (center (t+1) i) (hJ.1 (center t i)))
  rw [level]
  by_contra! bad
  exact hJ.2 (nested hj hi (fun dis => disjoint_left.mp dis
    (hJ.1 (center t i)) (center t i)) (by rw [level];omega))

variable {l : ℕ} {T : Finset ℕ} {d K : ℕ → ℕ}
structure Fits (l : ℕ) (T : Finset ℕ) (d : ℕ → ℕ) : Prop where
  rank : ∀ i ∈ T, i < 2^l
  radius : ∀ i ∈ T, 1 ≤ d i ∧ d i ≤ i+1

def grid (h : Fits l T d) (K : ℕ → ℕ) : Grid ℕ where
  axis := range (2^l)
  cells := cells l
  inside := fun _ => inside
  single := by
    intro i hi
    have e : block 0 i = {i} := by ext x; simp [within]
    exact e ▸ belongs (Nat.zero_le l) (mem_range.mp hi)
  height := ht
  nested := fun _ hi _ hj => nested hi hj
  parent := fun _ => parent
  T := T
  cell := fun i => block (d i).log2 i
  bin := fun i => (1+K i).log2
  assigned := by
    intro i hi
    obtain ⟨lo,up⟩ := h.radius i hi
    have cap := h.rank i hi
    refine ⟨belongs ?_ cap,center _ _⟩
    by_contra! bad
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    have := Nat.log2_self_le (show d i ≠ 0 by omega)
    omega

def shape (h : Fits l T d) (K : ℕ → ℕ) : (grid h K).Shape where
  start := start
  cap := 2^l
  bound := by
    intro I hi
    have sub := inside (l := l) hi
    obtain ⟨t,i,_,_,rfl⟩ := describe (l := l) hi
    rw [start_eq,size]
    have hp : 0 < 2^t := by positivity
    have hx : base t i + 2^t - 1 ∈ block t i := mem_Ico.mpr (by omega)
    exact Nat.le_of_pred_lt (mem_range.mp (sub hx))
  shape := by
    intro I hi
    obtain ⟨t,i,_,_,rfl⟩ := describe (l := l) hi
    rw [start_eq,size];rfl
  power := by
    intro I hi
    obtain ⟨t,i,_,_,rfl⟩ := describe (l := l) hi
    change _ = 2^ht (block t i)
    rw [level,size]

theorem scales (h : Fits l T d) (K : ℕ → ℕ) : ScaleData (grid h K) d K where
  convex := by
    intro j _ i hi a u v
    have hj := mem_Ico.mp (center (d j).log2 j)
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans u,v.trans_lt hj.2⟩
  span := by
    intro j hj i hi
    have z := mem_Ico.mp (center (d j).log2 j)
    have w := mem_Ico.mp (show i ∈ block (d j).log2 j from hi)
    have hp := Nat.log2_self_le (show d j ≠ 0 from Nat.ne_of_gt (h.radius j hj).1)
    omega
  len := by
    intro i _
    change d i ≤ 2*(block _ _).card
    rw [size,mul_comm,← pow_succ]
    exact Nat.lt_log2_self.le
  bin := fun _ _ => ⟨Nat.log2_self_le (by omega),Nat.lt_log2_self⟩
end
end Dag.Scale.Dyadic
