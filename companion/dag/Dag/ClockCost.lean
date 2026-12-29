import Dag.PathUnion

/-! Charging original-height subtrees to earlier merged leaves and
amortising the left tournament's exposure ages. -/
namespace Dag.Clock
open Finset Real
noncomputable section
variable {X Y : Type*} [DecidableEq Y] {hits : Finset X} {k : X → ℕ}

/-- number is zero on the spine. For an off-spine node it is its
zero-based index among off-spine subtrees at the same height and list.
The two heights have distinct colors, with the spine colored separately. -/
structure OrderedPaths (hits : Finset X) (k : X → ℕ) (Y : Type*) where
  visit : ℕ → X → Finset Y
  color : ℕ → Y → Fin 4
  listId : Y → ℕ
  number : ℕ → Y → ℕ
  merged : ℕ × ℕ → ℕ
  inject : Function.Injective merged
  unique : ∀ r v w, color r v = color r w → listId v = listId w →
    number r v = number r w → v = w
  perPath : ∀ r i, i ∈ hits → Set.InjOn (color r) ↑(visit r i)
  preceding : ∀ r i, i ∈ hits → ∀ v ∈ visit r i, ∀ a < (number r v + 1)*2^(2*r),
    merged (listId v,a) < k i

def OrderedPaths.pack (p : OrderedPaths hits k Y) : Paths (Y := Y) hits k where
  visit := p.visit
  small r i hi := by
    rw [← card_image_iff.mpr (p.perPath r i hi)]
    exact (card_le_univ _).trans (by simp)
  tickets r v := (range (2^(2*r))).image fun a =>
    (p.merged (p.listId v,p.number r v*2^(2*r)+a), p.color r v)
  enough := by
    intro r i hi v hv
    rw [card_image_of_injective _ (by
      intro a b e
      exact Nat.add_left_cancel (Prod.mk.inj (p.inject (Prod.mk.inj e).1)).2),card_range]
  earlier := by
    intro r i hi v hv z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact p.preceding r i hi v hv _ (by rw [Nat.succ_mul (p.number r v)]; exact Nat.add_lt_add_left (mem_range.mp ha) _)
  separate := by
    intro r v w ne
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,e⟩ := mem_image.mp hz'
    obtain ⟨eq,c⟩ := Prod.mk.inj e
    obtain ⟨l,t⟩ := Prod.mk.inj (p.inject eq)
    apply ne
    apply p.unique _ _ _ c.symm l.symm
    have hp : 0 < 2^(2*r) := by positivity
    have div (x j : ℕ) (h : j < 2^(2*r)) : (x*2^(2*r)+j)/2^(2*r) = x := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt h,zero_add]
    exact (div _ _ (mem_range.mp ha)).symm.trans
      ((congrArg (· / 2^(2*r)) t.symm).trans (div _ _ (mem_range.mp hb)))

theorem ages (s : Finset X) (age : X → ℕ) (one : ∀ i ∈ s, 0 < age i)
    (distinct : Set.InjOn age ↑s) (b : ℕ) :
    ∑ i ∈ s, logPlus b (age i) ≤ (b:ℝ) * (1/log 2) := by
  let F := fun a => logPlus b a
  have h : ∑ i ∈ s, logPlus b (age i) ≤ ∑ a ∈ Icc 1 b, F a := by
    rw [← sum_image (f := F) distinct]
    have e : ∑ a ∈ s.image age, F a = ∑ a ∈ (s.image age).filter (· ≤ b), F a := by
      symm
      apply sum_filter_of_ne
      intro a _ ne
      by_contra! bad
      have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      apply ne
      unfold F logPlus
      rw [max_eq_left (logb_nonpos (by norm_num) (by positivity)
        ((div_le_one hp).mpr (Nat.cast_le.mpr bad.le)))]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨ha,le⟩ := mem_filter.mp ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨one i hi,le⟩
    · exact fun _ _ _ => le_max_left _ _
  apply h.trans
  have eq (a) (ha : a ∈ Icc 1 b) : F a = logb 2 b - logb 2 a := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    have hp : (0:ℝ) < a := by exact_mod_cast lo
    have bp : (0:ℝ) < b := by exact_mod_cast lo.trans hi
    unfold F logPlus
    rw [max_eq_right (logb_nonneg (by norm_num) ((one_le_div hp).mpr (Nat.cast_le.mpr hi))),
      logb_div bp.ne' hp.ne']
  have fact (t : ℕ) : ∏ a ∈ Icc 1 t, (a:ℝ) = t.factorial := by
    induction t with
    | zero => simp
    | succ t ih =>
      have eq' : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by ext; simp;omega
      rw [eq',prod_insert (by simp),ih,Nat.factorial_succ,Nat.cast_mul]
  rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    ← logb_prod _ _ (fun i hi => (Nat.cast_pos.mpr (show 0 < i from (mem_Icc.mp hi).1)).ne'),
    fact,Nat.add_sub_cancel]
  linarith [Scale.factorial_log b]

theorem exposure {a b d x : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (bound : x ≤ 3*(a+d)) :
    logPlus x b ≤ 3 + logPlus a b + logPlus d a := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr ha
  have bp := Nat.cast_pos (α := ℝ) |>.mpr hb
  let D := max 1 ((d:ℝ)/a)
  have d1 : 1 ≤ D := le_max_left _ _
  have dp : 0 < D := by linarith
  have h : (x:ℝ)/b ≤ 2^3 * ((a:ℝ)/b) * D := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ bp.le
    have x' : (x:ℝ) ≤ 3*((a:ℝ)+d) := by exact_mod_cast bound
    linarith [(div_le_iff₀ hp).mp (show (d:ℝ)/a ≤ D from le_max_right _ _),
      mul_le_mul_of_nonneg_left d1 hp.le]
  have z := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [logb_mul (by positivity) dp.ne',logb_mul (by positivity) (by positivity),logb_pow,
    show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one] at z
  have logD : logb 2 D ≤ logPlus d a := by
    unfold D logPlus
    rcases le_total ((d:ℝ)/a) 1 with e | e
    · rw [max_eq_left e,logb_one]; exact le_max_left _ _
    · rw [max_eq_right e]; exact le_max_right _ _
  push_cast at z
  apply max_le
  · unfold logPlus; positivity
  · exact z.trans (add_le_add (add_le_add le_rfl (le_max_right _ _)) logD)

end
end Dag.Clock
