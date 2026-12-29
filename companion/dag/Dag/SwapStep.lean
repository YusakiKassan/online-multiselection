import Dag.Choices

/-! Theorem 5. One greedy transposition. R is strict reachability on
reference ranks. A cell may also contain padding. -/
namespace Dag.Scale.Grid
open Equiv Finset Decoding
noncomputable section
variable {g : Grid ℕ} {n : ℕ} {R : Graph ℕ}

def successors (R : Graph ℕ) (x : ℕ) (J : Finset ℕ) := by
  classical
  exact J.filter fun y => x = y ∨ R x y

structure Geometry (g : Grid ℕ) (n : ℕ) (R : Graph ℕ) : Prop where
  strict : ∀ {x y}, R x y → x < y
  trans : ∀ {x y z}, R x y → R y z → R x z
  real : ∀ j ∈ g.T, j < n
  convex : ∀ j ∈ g.T, ∀ i ∈ g.cell j, ∀ a, i ≤ a → a ≤ j → a ∈ g.cell j
  minimal : ∀ j ∈ g.T, ∀ x ∈ g.cell j, ¬ R x j
  degree : ∀ j ∈ g.T, (successors R j (g.cell j)).card ≤ 2^(g.bin j+1)

structure Ready (g : Grid ℕ) (n : ℕ) (R : Graph ℕ) (σ : Perm ℕ) (ts : List ℕ) : Prop where
  bounded : ∀ a < n, σ a < n
  order : ∀ i j, R (σ i) (σ j) → i < j
  group : ∀ i ∈ ts, σ i ∈ g.members (g.key i)
  inside : ∀ i ∈ ts, ∀ a ∈ g.cell i, σ a ∈ g.cell i

theorem key_level {a b} (h : g.key a = g.key b) : g.level a = g.level b :=
  congrArg g.height (congrArg Prod.fst h)

theorem member_cell {a b} (h : a ∈ g.members (g.key b)) :
    g.cell a = g.cell b := congrArg Prod.fst (mem_filter.mp h).2

theorem swap_order {σ : Perm ℕ} {j p : ℕ} (hp : p ≤ j)
    (order : ∀ i k, R (σ i) (σ k) → i < k)
    (minimal : ∀ a, p ≤ a → a ≤ j → ¬ R (σ a) (σ j))
    (maximal : ∀ a, p ≤ a → a ≤ j → ¬ R (σ p) (σ a)) :
    ∀ i k, R ((σ * swap j p) i) ((σ * swap j p) k) → i < k := by
  intro i k h
  simp only [Perm.mul_apply] at h
  have good := order _ _ h
  by_contra! bad
  by_cases e : i = j
  · rw [e,swap_apply_left] at h good
    by_cases f : k = j
    · rw [f,swap_apply_left] at good; omega
    by_cases f' : k = p
    · rw [f',swap_apply_right] at h; exact minimal p le_rfl hp h
    rw [swap_apply_of_ne_of_ne f f'] at h good
    exact maximal k good.le (by omega) h
  by_cases f : k = p
  · rw [f,swap_apply_right] at h good
    by_cases e' : i = p
    · rw [e',swap_apply_right] at good; omega
    rw [swap_apply_of_ne_of_ne e e'] at h good
    exact minimal i (by omega) good.le h
  have a : i ≤ swap j p i := by
    by_cases t : i = p
    · rw [t,swap_apply_right]; exact hp
    rw [swap_apply_of_ne_of_ne e t]
  have b : swap j p k ≤ k := by
    by_cases t : k = j
    · rw [t,swap_apply_left]; exact hp
    rw [swap_apply_of_ne_of_ne t f]
  omega

theorem greedy (G : Geometry g n R) {σ : Perm ℕ} {ts : List ℕ} {j a : ℕ}
    (fresh : j ∉ ts) (hj : j ∈ g.T) (marked : ∀ i ∈ ts, i ∈ g.T)
    (first : ∀ i ∈ ts, g.Earlier j i)
    (s : Ready g n R σ (j::ts)) (ha : a ∈ g.menu j) (live : a ∈ j::ts) :
    ∃ p ≤ j, Ready g n R (σ * swap j p) ts ∧
      σ a ∈ g.members (g.key j) ∧ σ p ∈ successors R (σ a) (g.cell j) := by
  classical
  obtain ⟨hg,aj⟩ := mem_filter.mp ha
  have ja := (g.assigned j hj).2
  have ga : σ a ∈ g.members (g.key j) := (mem_filter.mp hg).2 ▸ s.group a live
  have ac : a ∈ g.cell j := member_cell hg ▸ (g.assigned a (mem_filter.mp hg).1).2
  let S := (g.cell j).filter fun p => p ≤ j ∧ (σ a = σ p ∨ R (σ a) (σ p))
  obtain ⟨p,hp,best⟩ := exists_max_image S σ ⟨a,mem_filter.mpr ⟨ac,aj,.inl rfl⟩⟩
  obtain ⟨pc,pj,path⟩ := mem_filter.mp hp
  have carr := s.inside j (by simp)
  have seg (t) (u : p ≤ t) (v : t ≤ j) := G.convex j hj p pc t u v
  have fit (t) (ht : t ∈ ts) : p ∈ g.cell t ↔ j ∈ g.cell t := by
    have sub (h : ¬ Disjoint (g.cell j) (g.cell t)) :=
      g.nested _ (g.assigned _ hj).1 _ (g.assigned _ (marked t ht)).1 h
        (show g.level j ≤ g.level t by have := first t ht; unfold Earlier at this; omega)
    exact ⟨fun h => sub (fun d => disjoint_left.mp d pc h) ja,
      fun h => sub (fun d => disjoint_left.mp d ja h) pc⟩
  refine ⟨p,pj,?_,ga,mem_filter.mpr ⟨carr p pc,path⟩⟩
  constructor
  · intro i hi
    apply s.bounded
    have := G.real j hj
    by_cases e : i = j
    · rw [e,swap_apply_left]; omega
    by_cases f : i = p
    · rw [f,swap_apply_right]; assumption
    rw [swap_apply_of_ne_of_ne e f]; exact hi
  · apply swap_order pj s.order
    · intro t u v
      have gj := s.group j (by simp)
      exact G.minimal (σ j) (mem_filter.mp gj).1 (σ t)
        (by rw [member_cell gj]; exact carr t (seg t u v))
    · intro t u v e
      have h : R (σ a) (σ t) := path.elim (fun eq => eq.symm ▸ e) (fun r => G.trans r e)
      exact (G.strict e).not_ge (best t (mem_filter.mpr ⟨seg t u v,v,.inr h⟩))
  · intro i hi
    rw [Perm.mul_apply]
    by_cases e : i = j
    · exact (fresh (e ▸ hi)).elim
    by_cases f : i = p
    · subst i
      rw [swap_apply_right]
      rcases path with eq | r
      · have eap := σ.injective eq
        rw [← eap,(mem_filter.mp hg).2]
        exact s.group j (by simp)
      have h := s.group p (List.mem_cons_of_mem _ hi)
      exact False.elim (G.minimal (σ p) (mem_filter.mp h).1 _ (by
        rw [member_cell h]; exact s.inside p (List.mem_cons_of_mem _ hi) a (by
          have sub := g.nested _ (g.assigned _ hj).1 _ (g.assigned _ (marked p hi)).1
            (fun d => disjoint_left.mp d pc (g.assigned _ (marked p hi)).2)
            (show g.level j ≤ g.level p by have := first p hi; unfold Earlier at this; omega)
          exact sub ac)) r)
    rw [swap_apply_of_ne_of_ne e f]
    exact s.group _ (List.mem_cons_of_mem _ hi)
  · intro i hi t ht
    apply s.inside i (List.mem_cons_of_mem _ hi)
    by_cases e : t = j
    · rw [e,swap_apply_left]; exact (fit i hi).mpr (e ▸ ht)
    by_cases f : t = p
    · rw [f,swap_apply_right]; exact (fit i hi).mp (f ▸ ht)
    rw [swap_apply_of_ne_of_ne e f]; exact ht
end
end Dag.Scale.Grid
