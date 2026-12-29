import Dag.Blocking

/-! Appendix A. Conditional sampling by refreshing one step.
The law of the entire tape is invariant under that refresh. -/
namespace Dag.Compression
open Finset
noncomputable section

theorem Neighbours.parents_le (N : Neighbours) (draw : ℕ → Bool)
    {B : ℕ} (hb : 0 < B) (pool : Finset ℕ) :
    (N.parents draw B pool).card ≤ N.active.card := by
  have sub : pool.biUnion (N.group draw) ⊆ N.active := by
    intro i hi
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  apply le_trans _ (card_le_card sub)
  have dis : (↑pool : Set ℕ).PairwiseDisjoint (N.group draw) :=
    fun _ _ _ _ ne => N.grouping draw (Set.mem_univ _) (Set.mem_univ _) ne
  rw [card_biUnion dis]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro b _
  apply card_image_le.trans
  rw [card_range,blocks,Nat.div_le_iff_le_mul_add_pred hb]
  have := Nat.le_mul_of_pos_left (N.group draw b).card hb
  omega

def draws (t : ℕ) : ℕ := 2^(t+3)
instance (t : ℕ) : NeZero (draws t) := ⟨by unfold draws; positivity⟩
theorem draws_width (t) : (draws t : ℝ) = width t := by simp [draws,width]

variable {V R Ω : Type*} [Fintype Ω] [DecidableEq Ω]
  {rank : V → ℕ} {edges : Ω → List (V × V)}
  {μ : Law Ω} {F : ∀ w, Merges R rank (edges w)} {t j : ℕ}
  {active poolSize next sample : Ω → ℝ}

/-- All neighbors are fixed before the draw. Invariance is stated on
singletons of the tape space, with no bounds on any expected cost. -/
structure Half (μ : Law Ω) (F : ∀ w, Merges R rank (edges w)) (t j : ℕ)
    (active poolSize next sample : Ω → ℝ) where
  N : Ω → Neighbours
  pool : Ω → Finset ℕ
  redraw : ∀ w, Coins.Tape (pool w) (draws t) → Ω
  possible : ∀ w, ∃ u, redraw w u = w
  balance : ∀ z, μ.mean (fun w => (Coins.law (pool w) (draws t)).mean
    (fun u => if redraw w u = z then 1 else 0)) = μ.weight z
  current : ∀ w, active w = (N w).active.card
  other : ∀ w, poolSize w = (pool w).card
  updated : ∀ w u, next (redraw w u) ≤ newCount (N w) u
  sampled : ∀ w u, sample (redraw w u) =
    ((pool w).filter (fun i => Coins.draw u i)).card
  inside : ∀ w a, a ∈ (N w).active → (range ((N w).degree a)).image ((N w).nbr a) ⊆ pool w
  choice : ∀ w u, Choice (F (redraw w u)) j (N w) (Coins.draw u)

namespace Half
variable (s : Half μ F t j active poolSize next sample)

include s in
theorem average (f : Ω → ℝ) :
    μ.mean f = μ.mean (fun w => (Coins.law (s.pool w) (draws t)).mean
      (fun u => f (s.redraw w u))) := by
  let term (z w : Ω) := (Coins.law (s.pool w) (draws t)).mean
    (fun u => if s.redraw w u = z then 1 else 0)
  have point (w : Ω) :
      (Coins.law (s.pool w) (draws t)).mean (fun u => f (s.redraw w u)) =
        ∑ z, f z * term z w := by
    let p := Coins.law (s.pool w) (draws t)
    have inner (z) : f z * term z w = p.mean
        (fun u => f z * (if s.redraw w u = z then 1 else 0)) :=
      (p.scale _ _).symm
    simp_rw [inner]
    rw [← p.series univ (fun z u => f z * (if s.redraw w u = z then 1 else 0))]
    simp [p]
  simp_rw [point]
  rw [μ.series univ (fun z w => f z * term z w)]
  change ∑ z, μ.weight z * f z = _
  apply sum_congr rfl
  intro z _
  rw [μ.scale (f z) (term z),mul_comm]
  exact congrArg (fun r => f z * r) (s.balance z).symm

include s in
theorem sample_mean : μ.mean sample * width t = μ.mean poolSize := by
  have eq (w) : (Coins.law (s.pool w) (draws t)).mean (fun u => sample (s.redraw w u)) =
      poolSize w / width t := by
    simp_rw [s.sampled,s.other,Coins.sampled_count,draws_width]
  rw [s.average sample]
  simp_rw [eq,div_eq_inv_mul]
  rw [μ.scale]
  have hp : 0 < width t := by linarith [width_low t]
  field_simp

include s in
theorem blocked (w) : width t * next w ≤ active w + width t * sample w := by
  obtain ⟨u,hu⟩ := s.possible w
  have h := s.updated w u
  have e := s.sampled w u
  rw [hu] at h e
  rw [s.current,e,← draws_width]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  unfold newCount
  rw [mul_comm (draws t : ℝ),mul_comm (draws t : ℝ)]
  exact_mod_cast (s.N w).parent_count (Coins.draw u) (draws t)
    ((s.pool w).filter (fun i => Coins.draw u i))

include s in
theorem fewer (w) : next w ≤ active w := by
  obtain ⟨u,hu⟩ := s.possible w
  have h := s.updated w u
  rw [hu] at h
  rw [s.current]
  exact h.trans (Nat.cast_le.mpr ((s.N w).parents_le _ (Nat.pos_of_ne_zero (NeZero.ne _)) _))

include s in
theorem losses [Fintype R] :
    μ.mean (fun w => ((F w).losses j).card) ≤ width t * μ.mean active := by
  rw [s.average (fun w => ((F w).losses j).card),← μ.scale]
  apply μ.mono
  intro w
  have h := Coins.loss_mean (B := draws t) (s.N w) (s.inside w)
    (fun u => edges (s.redraw w u)) (fun u => F (s.redraw w u)) (s.choice w)
  rw [draws_width] at h
  apply h.trans
  rw [s.current,mul_comm (width t)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

end Half
end
end Dag.Compression
