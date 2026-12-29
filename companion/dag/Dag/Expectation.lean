import Dag.Buffer

/-! Section 9. Finite weighted tapes, one shared event and adaptive requests.
The estimates on a cost function are hypotheses. -/
namespace Dag

open Finset Real
variable {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]

structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  total : ∑ w, weight w = 1

noncomputable def Law.mean (μ : Law Ω) (f : Ω → ℝ) : ℝ :=
  ∑ w, μ.weight w * f w

noncomputable def Law.mass (μ : Law Ω) (bad : Finset Ω) : ℝ :=
  ∑ w ∈ bad, μ.weight w

omit [DecidableEq Ω] in
theorem Law.mean_nonneg (μ : Law Ω) {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ μ.mean f := sum_nonneg fun w _ => mul_nonneg (μ.nonneg w) (h w)

theorem Law.event_bound (μ : Law Ω) (bad : Finset Ω) (t f : Ω → ℝ)
    {a c z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ w, 0 ≤ f w) (good : ∀ w ∉ bad, t w ≤ c * (a + f w))
    (worst : ∀ w, t w ≤ z) :
    μ.mean t ≤ c * (a + μ.mean f) + μ.mass bad * z := by
  calc
    _ ≤ ∑ w, (μ.weight w * (c * a) + c * (μ.weight w * f w) +
        (if w ∈ bad then μ.weight w else 0) * z) := by
      apply sum_le_sum
      intro w _
      have hw := μ.nonneg w
      by_cases h : w ∈ bad
      · rw [if_pos h]
        apply (mul_le_mul_of_nonneg_left (worst w) hw).trans
        have := hf w
        exact le_add_of_nonneg_left (by positivity)
      · rw [if_neg h, zero_mul, add_zero]
        exact (mul_le_mul_of_nonneg_left (good w h) hw).trans_eq (by ring)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, μ.total, ← mul_sum,
        ← sum_mul, sum_ite_mem, univ_inter]
      unfold mean mass
      ring

private theorem log_two_n {n : ℕ} (hn : 1 ≤ n) :
    logb 2 (2 * (n : ℝ)) ≤ 2 * n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : 2 * (n : ℝ) ≤ 2 ^ (2 * n) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * n)).le
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [logb_pow, show logb 2 2 = 1 from div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at hlog
  simpa using hlog

private theorem bad_charge {p W D : ℝ} {n m : ℕ} (hn : 1 ≤ n)
    (hp : 0 ≤ p) (hw : 0 ≤ W) (h : p * (n : ℝ) ^ 3 ≤ D) :
    p * (W * (m + (n : ℝ) * logb 2 (2 * n))) ≤ 2 * W * D * (n + m) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n : ℝ)^3 := one_le_pow₀ h1
  have h3 : (n : ℝ) ≤ (n : ℝ)^3 := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  have hm : (m : ℝ) ≤ (n : ℝ)^3 * m := le_mul_of_one_le_left (by positivity) h2
  have hl := mul_le_mul_of_nonneg_left (log_two_n hn) (Nat.cast_nonneg (α := ℝ) n)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  have limit : (m : ℝ) + n * logb 2 (2 * (n : ℝ)) ≤
      2 * (n : ℝ)^3 * (n + m) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ p * (W * (2 * (n : ℝ)^3 * (n + m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left limit hw) hp
    _ = 2 * W * (p * (n : ℝ)^3) * (n + m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (by positivity)) (by positivity)

/-- The same bad set must work for every composition. The two good-event
terms allow the outer large extraction and the aggregate remaining cost. -/
theorem adaptive_time {E : Graph V} {xs : List V} (he : Extension E xs)
    (hn : 1 ≤ Fintype.card V) (μ : Law Ω) (bad : Finset Ω)
    (B m : ℕ) (time : Ω → List ℕ → ℝ)
    {C W D : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W) (hd : 0 ≤ D)
    (rare : μ.mass bad * (Fintype.card V : ℝ)^3 ≤ D)
    (fast : ∀ w ∉ bad, ∀ bs, Composition (Fintype.card V) bs →
      time w bs ≤ C * (Fintype.card V + (m : ℝ) +
        L E (Buffer.schedule B 0 (Fintype.card V) bs)) +
        C * (Fintype.card V + (m : ℝ) + L E bs))
    (worst : ∀ w bs, Composition (Fintype.card V) bs →
      time w bs ≤ W * (m + (Fintype.card V : ℝ) * logb 2 (2 * Fintype.card V)))
    (ask : Ω → Request V) :
    let sizes := fun w => requests (ask w) [] xs
    μ.mean (fun w => time w (sizes w)) ≤
      (3 * C + 2 * W * D) * (Fintype.card V + (m : ℝ) + μ.mean (fun w => L E (sizes w))) := by
  let n := Fintype.card V
  let sizes := fun w => requests (ask w) [] xs
  let f := fun w => L E (sizes w)
  have ha := (acyclic_iff_extension E).mpr ⟨_,he⟩
  have comp : ∀ w, Composition n (sizes w) := fun w => (adaptive_correct he (ask w)).1
  have fl : ∀ w, 0 ≤ f w := fun w => L_nonneg ha _
  have good : ∀ w ∉ bad, time w (sizes w) ≤ 3 * C * (n + (m : ℝ) + f w) := by
    intro w h
    apply (fast w h _ (comp w)).trans
    have hs := mul_le_mul_of_nonneg_left (Buffer.split_log ha B (comp w)) hc
    have h1 := mul_nonneg hc (fl w)
    have h2 := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) m)
    unfold n f at *
    linarith
  have bound := μ.event_bound bad (fun w => time w (sizes w)) f
    (by positivity) (by positivity) fl good (fun w => worst w _ (comp w))
  have pm : 0 ≤ μ.mass bad := sum_nonneg fun w _ => μ.nonneg w
  have adj := bad_charge (m := m) hn pm hw rare
  have bonus := mul_nonneg (mul_nonneg hw hd) (μ.mean_nonneg fl)
  change μ.mean (fun w => time w (sizes w)) ≤ (3 * C + 2 * W * D) * (n + (m : ℝ) + μ.mean f)
  unfold n at *
  linarith
end Dag
