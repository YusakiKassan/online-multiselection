import Dag.Early

/-! Greedy selection of a block of marks for the predecessor tail.
The segment is processed from right to left. -/
namespace Dag.Scale.Weak
open Finset Real Decoding
noncomputable section
variable {s : Finset ℕ} {D k m n : ℕ}

def suffix (s : Finset ℕ) (q : ℕ) := s.filter (fun i => q ≤ i)

theorem select (hp : 0 < k) (hk : k ≤ s.card) :
    ∃ q ∈ s, (suffix s q).card = k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := card_pos.mp (hp.trans_le hk)
    let a := s.min' he
    have ha : a ∈ s := min'_mem _ _
    have low : ∀ i ∈ s, a ≤ i := fun i hi => min'_le _ i hi
    rcases hk.eq_or_lt with eq | lt
    · exact ⟨a,ha,by rw [suffix,filter_true_of_mem low,eq]⟩
    have card := card_erase_add_one ha
    obtain ⟨q,hq,h⟩ := ih _ (erase_ssubset ha) (by omega)
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    have l := low q hq
    refine ⟨q,hq,Eq.trans (congrArg Finset.card ?_) h⟩
    ext x
    simp only [suffix,mem_filter,mem_erase]
    constructor
    · exact fun z => ⟨⟨by have := z.2; omega,z.1⟩,z.2⟩
    · exact fun z => ⟨z.1.2,z.2⟩

def wide (s : Finset ℕ) (q D : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  (suffix s q).filter fun i => k ≤ D * b i

def good (s : Finset ℕ) (D : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  ∃ q ∈ s, (suffix s q).card = k ∧ k ≤ 4*(wide s q D b k).card

theorem maximum (nonempty : s.Nonempty) (dp : 0 < D) (b : ℕ → ℕ)
    (pos : ∀ i ∈ s, 0 < b i) :
    ∃ k q : ℕ, 0 < k ∧ q ∈ s ∧ (suffix s q).card = k ∧
      k ≤ 4*(wide s q D b k).card ∧ ¬ good s D b (2*k) := by
  classical
  let A := (range (s.card+1)).filter (good s D b)
  obtain ⟨j,hj,eq⟩ := select (show 0 < 1 by decide) (card_pos.mpr nonempty)
  have w : j ∈ wide s j D b 1 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hj,le_rfl⟩,Nat.mul_pos dp (pos j hj)⟩
  have init : 1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by have := card_pos.mpr nonempty;omega),
    j,hj,eq,by have : 0 < (wide s j D b 1).card := card_pos.mpr ⟨_,w⟩;omega⟩
  have ne : A.Nonempty := ⟨1,init⟩
  let k := A.max' ne
  have low : 1 ≤ k := le_max' _ _ init
  obtain ⟨q,hq,hk,hc⟩ := (mem_filter.mp (max'_mem A ne)).2
  refine ⟨k,q,low,hq,hk,hc,?_⟩
  intro h
  obtain ⟨a,_,ea,_⟩ := id h
  have bound := card_filter_le s (fun i => a ≤ i)
  change (suffix s a).card ≤ s.card at bound
  have hi : 2*k ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have : 2*k ≤ k := le_max' _ _ hi
  omega

def narrow (s : Finset ℕ) (lo q D : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  (suffix s lo).filter fun j => j < q ∧ D*b j < 2*k

theorem many {lo q : ℕ} {b : ℕ → ℕ} (hp : 0 < k) (hl : lo ∈ s)
    (hlo : (suffix s lo).card = 2*k) (hq : (suffix s q).card = k)
    (h : ¬ good s D b (2*k)) :
    lo < q ∧ (k+3)/4 ≤ (narrow s lo q D b k).card := by
  have notwide : 4*(wide s lo D b (2*k)).card < 2*k :=
    lt_of_not_ge fun e => h ⟨lo,hl,hlo,e⟩
  constructor
  · by_contra! he
    have sub : suffix s lo ⊆ suffix s q := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,he.trans (mem_filter.mp hi).2⟩
    have := card_le_card sub
    omega
  have sub : suffix s lo ⊆ suffix s q ∪ wide s lo D b (2*k) ∪ narrow s lo q D b k := by
    intro i hi
    by_cases e : q ≤ i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,e⟩))
    by_cases r : 2*k ≤ D*b i
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,r⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,lt_of_not_ge e,lt_of_not_ge r⟩)
  have := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

theorem width_pos (bs : List ℕ) {i : ℕ} (hi : i < bs.sum) : 0 < width bs i := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b t ih =>
    rw [List.sum_cons] at hi
    rw [width]
    split
    · omega
    · exact ih (by omega)

theorem early_cost {a w : ℕ} (hm : 24 ≤ m) (ha : 0 < a) (hw : 0 < w)
    (low : k ≤ 4*a) (high : w * 2^(m/2) ≤ 2*k) :
    (2:ℝ)*k*m ≤ 32*((a:ℝ) * (0 - logb 2 (2 * exp 1 * w / a))) := by
  have h1 : (w:ℝ) * 2^(m/2) ≤ 8*(a:ℝ) := by
    exact_mod_cast (show w * 2^(m/2) ≤ 8*a by omega)
  have hl := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  have two : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [logb_mul (by positivity) (by positivity),logb_pow,two,
    show (8:ℝ) = 2^3 by norm_num,logb_mul (by positivity) (by positivity),logb_pow,two] at hl
  have mh : (24:ℝ) ≤ m := by exact_mod_cast hm
  have half : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  have neg : (m:ℝ)/4 ≤ 0 - logb 2 (2 * exp 1 * w / a) := by
    rw [logb_div (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),two,show logb 2 (exp 1) = 1 / log 2 by rw [logb,log_exp]]
    push_cast at hl
    linarith [inv_ln]
  have k' : (k:ℝ) ≤ 4*a := by exact_mod_cast low
  linarith [mul_le_mul_of_nonneg_left neg (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right k' (Nat.cast_nonneg (α := ℝ) m)]
end
end Dag.Scale.Weak
