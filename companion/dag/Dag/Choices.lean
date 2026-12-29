import Dag.Realize

/-! Theorem 5. A history chooses a slot, not its current label.
There is a product of factorials of such histories. -/
namespace Dag.Scale.Grid
open Equiv Finset Decoding
noncomputable section
variable (g : Grid ℕ)

def level (i : ℕ) := g.height (g.cell i)
def Earlier (i j : ℕ) : Prop :=
  g.level i < g.level j ∨ (g.level i = g.level j ∧ j ≤ i)

theorem schedule_exists : ∃ ts : List ℕ,
    ts.Nodup ∧ ts.toFinset = g.T ∧ ts.Pairwise g.Earlier := by
  classical
  letI : IsTrans ℕ g.Earlier := ⟨by unfold Earlier; intros; omega⟩
  letI : IsAntisymm ℕ g.Earlier := ⟨by unfold Earlier; intros; omega⟩
  letI : IsTotal ℕ g.Earlier := ⟨by unfold Earlier; intros; omega⟩
  exact ⟨_,sort_nodup g.Earlier g.T, sort_toFinset _ _, sort_sorted _ _⟩

def menu (j : ℕ) := (g.members (g.key j)).filter fun i => i ≤ j

private theorem left_product (s : Finset ℕ) :
    ∏ j ∈ s, (s.filter fun i => i ≤ j).card = s.card.factorial := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | h
    · simp [e]
    let t := s.max' h
    have ht : t ∈ s := max'_mem _ _
    have bound : ∀ j ∈ s, j ≤ t := fun _ hj => le_max' _ _ hj
    rw [← prod_erase_mul _ _ ht,filter_true_of_mem bound,← card_erase_add_one ht,
      Nat.factorial_succ,mul_comm (s.erase t).card.succ]
    congr 1
    apply Eq.trans _ (ih _ (erase_ssubset ht))
    refine prod_congr rfl fun j hj => congrArg card ?_
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    ext i
    simp only [mem_filter,mem_erase]
    have := bound j hj
    constructor
    · exact fun h => ⟨⟨by have := h.2; omega,h.1⟩,h.2⟩
    · exact fun h => ⟨h.1.2,h.2⟩

def plays := g.T.pi (β := fun _ => ℕ) g.menu

theorem plays_card : g.plays.card = g.histories.card := by
  rw [plays,card_pi,hist_card,← prod_fiberwise_of_maps_to
    (g := g.key) (t := g.keys) (fun _ hi => mem_image_of_mem _ hi)]
  refine prod_congr rfl fun k _ => ?_
  apply Eq.trans _ (left_product (g.members k))
  exact prod_congr rfl fun j hj => by rw [menu,(mem_filter.mp hj).2]

/-- Reindex the permutation inputs bijectively by vectors of source slots. -/
def address (h : g.Input) (i : ℕ) : ℕ :=
  if hh : h ∈ g.histories then if hi : i ∈ g.T then
    (Fintype.equivOfCardEq (α := ↥g.histories) (β := ↥g.plays)
      (by simp [g.plays_card]) ⟨h,hh⟩).val i hi else 0 else 0

theorem chosen {h} (hh : h ∈ g.histories) (i : ℕ) (hi : i ∈ g.T) :
    g.address h i ∈ g.menu i := by
  rw [address,dif_pos hh,dif_pos hi]
  exact mem_pi.mp (Subtype.property _) i hi

theorem addresses_injective {h h'} (hh : h ∈ g.histories) (hh' : h' ∈ g.histories)
    (eq : ∀ i ∈ g.T, g.address h i = g.address h' i) : h = h' := by
  let e := Fintype.equivOfCardEq (α := ↥g.histories) (β := ↥g.plays) (by simp [g.plays_card])
  have en : e ⟨h,hh⟩ = e ⟨h',hh'⟩ := by
    apply Subtype.ext
    funext i hi
    simpa only [address,dif_pos hh,dif_pos hh',dif_pos hi] using eq i hi
  exact congrArg Subtype.val (e.injective en)

def before (σ : Perm ℕ) : Record → ℕ → Perm ℕ
  | [], _ => σ
  | (j,p)::r, i => if i = j then σ else before (σ * swap j p) r i

def stamp (σ : Perm ℕ) : Record → ℕ → ℕ
  | [], i => σ i
  | (j,p)::r, i => if i = j then σ p else stamp (σ * swap j p) r i

variable {g}
theorem lower_slot {σ : Perm ℕ} {r : Record} {i j : ℕ}
    (hr : Legal r) (hi : i ∈ r.map Prod.fst)
    (bound : ∀ t ∈ r.map Prod.fst, g.level t ≤ g.level i → t < j)
    (sorted : (r.map Prod.fst).Pairwise g.Earlier) :
    ∃ a < j, stamp σ r i = σ a := by
  induction r generalizing σ with
  | nil => simp at hi
  | cons e r ih =>
    rcases e with ⟨t,p⟩
    simp only [List.map_cons,List.pairwise_cons,List.mem_cons] at hi sorted bound
    have hp : p ≤ t := hr (t,p) (by simp)
    rw [stamp]
    split
    · subst i
      exact ⟨p,lt_of_le_of_lt hp (bound t (.inl rfl) le_rfl),rfl⟩
    · rename_i ne
      have h := hi.resolve_left ne
      have lt := bound t (.inl rfl) (by have := sorted.1 i h; unfold Earlier at this; omega)
      obtain ⟨a,ha,ea⟩ := ih (σ := σ * swap t p)
        (fun e he => hr e (List.mem_cons_of_mem _ he)) h
        (fun x hx => bound x (.inr hx)) sorted.2
      refine ⟨swap t p a,?_,ea⟩
      by_cases ht : a = t
      · rw [ht,swap_apply_left]; omega
      by_cases hpa : a = p
      · rw [hpa,swap_apply_right]; omega
      rw [swap_apply_of_ne_of_ne ht hpa]
      exact ha

theorem distinct_stamp {σ : Perm ℕ} {r : Record}
    (hr : Legal r) (nd : (r.map Prod.fst).Nodup)
    (sorted : (r.map Prod.fst).Pairwise g.Earlier)
    {i j : ℕ} (hi : i ∈ r.map Prod.fst) (hj : j ∈ r.map Prod.fst)
    (lev : g.level i = g.level j) (eq : stamp σ r i = stamp σ r j) : i = j := by
  induction r generalizing σ with
  | nil => simp at hi
  | cons e r ih =>
    rcases e with ⟨t,p⟩
    simp only [List.map_cons,List.pairwise_cons,List.nodup_cons,List.mem_cons] at hi hj nd sorted
    have leg : Legal r := fun e he => hr e (List.mem_cons_of_mem _ he)
    have diff (x) (hx : x ∈ r.map Prod.fst) (hl : g.level x = g.level t) :
        stamp (σ * swap t p) r x ≠ σ p := by
      obtain ⟨a,ha,e⟩ := lower_slot (σ := σ * swap t p) leg hx (j := t) (g := g) (by
        intro u hu hu'
        have hne : t ≠ u := fun h => nd.1 (h.symm ▸ hu)
        have h := sorted.1 u hu
        unfold Earlier at h
        omega) sorted.2
      rw [e,Perm.mul_apply]
      exact fun he => ha.ne ((swap t p).injective ((σ.injective he).trans (swap_apply_left _ _).symm))
    simp only [stamp] at eq
    split_ifs at eq with a b b
    · exact a.trans b.symm
    · exact (diff j (hj.resolve_left b) (lev.symm.trans (congrArg g.level a)) eq.symm).elim
    · exact (diff i (hi.resolve_left a) (lev.trans (congrArg g.level b)) eq).elim
    · exact ih leg nd.2 sorted.2 (hi.resolve_left a) (hj.resolve_left b) eq
end
end Dag.Scale.Grid
