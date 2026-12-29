import Dag.Compressed

/-! Split equal endpoints into leaves by record identity. Parallel
input records are distinct elements of R. -/
namespace Dag.Compression.Build
open Finset
noncomputable section
variable {V R : Type*} [DecidableEq V] [Fintype R] (f : R → V) (rank : V → ℕ)

def fiber (x) := univ.filter fun r => f r = x
def index (r) := ((fiber f (f r)).equivFin ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).val
def leaf (D : ℕ) (r) := Nat.pair (rank (f r)) (index f r / D)

theorem index_eq {r s} (eq : f r = f s) (h : index f r = index f s) : r = s := by
  let num (x : V) (r) (e : f r = x) :=
    ((fiber f x).equivFin ⟨r,mem_filter.mpr ⟨mem_univ _,e⟩⟩).val
  have e : num (f r) r rfl = num (f s) s rfl := h
  have same : num (f s) r eq = num (f s) s rfl := by
    apply Eq.trans _ e
    have aux (x : V) (h : f r = x) : num x r h = num (f r) r rfl := by subst x;rfl
    exact aux _ eq
  exact congrArg Subtype.val ((fiber f (f s)).equivFin.injective (Fin.ext same))

theorem degree (inj : Function.Injective rank) {D : ℕ} (dp : 0 < D) (a : ℕ) :
    (univ.filter fun i => leaf f rank D i = a).card ≤ D := by
  apply le_trans _ (card_range D).le
  apply card_le_card_of_injOn (fun i => index f i % D) (fun _ _ => mem_range.mpr (Nat.mod_lt _ dp))
  intro i hi j hj e
  have h := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  unfold leaf at h
  have pair := congrArg Nat.unpair h
  simp only [Nat.unpair_pair,Prod.mk.injEq] at pair
  apply index_eq f (inj pair.1)
  have eq := Nat.div_add_mod (index f i) D
  change index f i % D = index f j % D at e
  rw [pair.2,e] at eq
  exact eq.symm.trans (Nat.div_add_mod _ _)

variable [Fintype V]
theorem leaves {D : ℕ} (dp : 0 < D) (hc : Fintype.card R ≤ D * Fintype.card V) :
    (univ.image (leaf f rank D)).card ≤ 2*Fintype.card V := by
  classical
  let spans := fun x => (range (blocks D (fiber f x).card)).image (Nat.pair (rank x))
  have sub : univ.image (leaf f rank D) ⊆ univ.biUnion spans := by
    intro a ha
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    have z : index f r < (fiber f (f r)).card := Fin.isLt _
    refine mem_biUnion.mpr ⟨f r,mem_univ _,mem_image.mpr ⟨index f r/D,mem_range.mpr ?_,rfl⟩⟩
    rw [blocks,Nat.lt_div_iff_mul_lt dp]
    have := Nat.div_mul_le_self (index f r) D
    omega
  have cnt : (univ.image (leaf f rank D)).card ≤ ∑ x, blocks D (fiber f x).card :=
    ((card_le_card sub).trans card_biUnion_le).trans
      (sum_le_sum fun x _ => card_image_le.trans (card_range _).le)
  have total : ∑ x, (fiber f x).card = Fintype.card R := by
    rw [← card_univ (α := R)]
    exact (card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)).symm
  apply cnt.trans
  apply Nat.le_of_mul_le_mul_right _ dp
  rw [sum_mul]
  have h := sum_le_sum (s := univ) fun x _ => (Nat.div_mul_le_self
    ((fiber f x).card + D - 1) D).trans (Nat.sub_le _ _)
  rw [sum_add_distrib,total,sum_const,card_univ,smul_eq_mul] at h
  unfold blocks
  linarith
end
end Dag.Compression.Build
