import Dag.Density
import Dag.Decoding

/-! Counting the multiplicity of a recorded history. Products of choices
are taken over the actual groups, without a fixed-scale restriction. -/
namespace Dag.Scale
open Finset Real
noncomputable section

theorem factorial_log (m : ℕ) :
    (m:ℝ) * (logb 2 m - 1/log 2) ≤ logb 2 m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, logb_mul (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
    push_cast
    have h : (m:ℝ) * (logb 2 ((m:ℝ)+1) - logb 2 m) ≤ 1 / log 2 := by
      cases m with
      | zero => simp; positivity
      | succ m => simpa using log_ratio (by positivity : 0 < (↑(m+1):ℝ)) (by positivity : 0 < (↑(m+1):ℝ) + 1)
    linarith

theorem product_mean {α : Type*} (s : Finset α) (d : α → ℕ) (v : ℕ)
    (bound : ∑ i ∈ s, d i ≤ s.card * 2^(v+1)) :
    ∏ i ∈ s, d i ≤ ∏ _i ∈ s, 2^(v+1) := by
  by_cases hp : ∀ i ∈ s, 0 < d i
  · let u := (2:ℝ)^(v+1)
    have up : 0 < u := by unfold u; positivity
    have dp (i) (h : i ∈ s) : (0:ℝ) < d i := Nat.cast_pos.mpr (hp i h)
    have avg : ∑ i ∈ s, (d i : ℝ) ≤ ∑ _i ∈ s, u := by
      rw [sum_const,nsmul_eq_mul]
      unfold u
      exact_mod_cast bound
    have h := sum_le_sum (s := s) fun i hi => log_ratio up (dp i hi)
    rw [← mul_sum, ← sum_mul, sum_sub_distrib, sum_sub_distrib] at h
    have neg := h.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr avg)
      (by positivity))
    have hl := sub_nonpos.mp (nonpos_of_mul_nonpos_right neg up)
    rw [← logb_prod _ _ (fun i hi => (dp i hi).ne'),
      ← logb_prod _ _ (fun _ _ => up.ne')] at hl
    have le := (logb_le_logb (by norm_num : (1:ℝ)<2) (prod_pos dp)
      (prod_pos (fun _ _ => up))).mp hl
    unfold u at le
    exact_mod_cast le
  · push Not at hp
    obtain ⟨i,hi,h0⟩ := hp
    rw [prod_eq_zero hi (Nat.eq_zero_of_le_zero h0)]
    exact Nat.zero_le _

namespace Grid
abbrev Key := Finset ℕ × ℕ
variable (g : Grid ℕ)
def key (i : ℕ) := (g.cell i, g.bin i)
def keys := g.T.image g.key
def members (k : Key) := g.T.filter fun i => g.key i = k
def mult (i : ℕ) := (g.members (g.key i)).card

theorem mult_eq (i : ℕ) : g.mult i = (g.group (g.cell i) (g.bin i)).card := by
  simp [mult, members, key, group, Prod.mk.injEq]

theorem mult_pos {i} (hi : i ∈ g.T) : 0 < g.mult i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

abbrev Input := (k : Key) → k ∈ g.keys → List ℕ
def histories : Finset g.Input :=
  g.keys.pi (β := fun _ => List ℕ) fun k => (g.members k).toList.permutations.toFinset

theorem hist_card : g.histories.card = ∏ k ∈ g.keys, (g.members k).card.factorial := by
  rw [histories,card_pi]
  refine prod_congr rfl fun k _ => ?_
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

theorem hist_pos : 0 < g.histories.card := by
  rw [hist_card]
  exact prod_pos fun _ _ => Nat.factorial_pos _

theorem hist_log :
    ∑ i ∈ g.T, (logb 2 (g.mult i) - 1/log 2) ≤ logb 2 g.histories.card := by
  rw [hist_card,Nat.cast_prod,logb_prod _ _ (fun _ _ =>
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')]
  rw [← sum_fiberwise_of_maps_to (g := g.key) (t := g.keys)
    (fun _ hi => mem_image_of_mem _ hi)]
  refine sum_le_sum fun k hk => ?_
  calc
    _ = ∑ _i ∈ g.members k, (logb 2 (g.members k).card - 1/log 2) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mult,(mem_filter.mp hi).2]
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact factorial_log _

theorem multiplicity (d : ℕ → ℕ)
    (hd : ∀ k ∈ g.keys, ∑ i ∈ g.members k, d i ≤ (g.members k).card * 2^(k.2+1)) :
    ∏ i ∈ g.T, d i ≤ ∏ i ∈ g.T, 2^(g.bin i + 1) := by
  have h : ∀ i ∈ g.T, g.key i ∈ g.keys := fun _ hi => mem_image_of_mem _ hi
  rw [← prod_fiberwise_of_maps_to h, ← prod_fiberwise_of_maps_to h
    (fun i => (2:ℕ)^(g.bin i+1))]
  apply prod_le_prod'
  intro k hk
  apply (product_mean _ _ _ (hd _ hk)).trans
  apply le_of_eq
  refine prod_congr rfl fun i hi => ?_
  have e : g.bin i = k.2 := congrArg Prod.snd (mem_filter.mp hi).2
  rw [e]

open Decoding
/-- The combinatorial data required of a swap construction. Each input
independently orders each group. Once the record is known, a vector of
initial choices must distinguish inputs. -/
structure Encoding {V : Type*} [DecidableEq V] [Fintype V] (E : Graph V) (ref : List V) where
  targets : List ℕ
  nodup : targets.Nodup
  slots : targets.toFinset = g.T
  record : g.Input → Record
  allowed : ∀ h ∈ g.histories, Legal (record h) ∧ (record h).map Prod.fst = targets
  realized : ∀ h ∈ g.histories, ∃ ys, Extension E ys ∧
    ∀ i ∈ targets, ∃ hi : i < ys.length, ∃ hp : play (record h) i < ref.length,
      ys[i] = ref[play (record h) i]
  options : Record → ℕ → Finset ℕ
  pick : g.Input → ℕ → ℕ
  pick_mem : ∀ h ∈ g.histories, ∀ i ∈ g.T, pick h i ∈ options (record h) i
  recover : ∀ h ∈ g.histories, ∀ h' ∈ g.histories, record h = record h' →
    (∀ i ∈ g.T, pick h i = pick h' i) → h = h'
  degree : ∀ h ∈ g.histories, ∀ k ∈ g.keys,
    ∑ i ∈ g.members k, (options (record h) i).card ≤ (g.members k).card * 2^(k.2+1)

variable {g} {V : Type*} [DecidableEq V] [Fintype V] {E : Graph V} {ref : List V} {bs : List ℕ}

theorem Encoding.bound (c : g.Encoding E ref) (h : Extension E ref)
    (hc : Composition (Fintype.card V) bs) :
    g.histories.card ≤ (M E bs * ∏ i ∈ g.T, width bs i) *
      ∏ i ∈ g.T, 2^(g.bin i+1) := by
  let R := g.histories.image c.record
  have hr := records_bound h hc c.targets c.nodup R
    (by intro r hr; obtain ⟨a,ha,rfl⟩ := mem_image.mp hr; exact c.allowed a ha)
    (by intro r hr; obtain ⟨a,ha,rfl⟩ := mem_image.mp hr; exact c.realized a ha)
  rw [c.slots] at hr
  apply le_trans _ (Nat.mul_le_mul_right _ hr)
  have maps : Set.MapsTo c.record (↑g.histories) (↑R) := fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise maps]
  conv_rhs => rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r hr' => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr'
  apply le_trans _ (g.multiplicity (fun i => (c.options (c.record a) i).card) (c.degree a ha))
  rw [← card_pi (α := fun _ => ℕ) g.T (c.options (c.record a))]
  apply card_le_card_of_injOn (fun h i _ => c.pick h i)
  · intro y hy
    obtain ⟨hy',eq⟩ := mem_filter.mp hy
    rw [← eq]
    exact mem_pi.mpr fun i hi => c.pick_mem _ hy' i hi
  · intro y hy z hz eq
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    obtain ⟨hz',ez⟩ := mem_filter.mp hz
    exact c.recover y hy' z hz' (ey.trans ez.symm) fun i hi => congrFun (congrFun eq i) hi
end Grid
end
end Dag.Scale
