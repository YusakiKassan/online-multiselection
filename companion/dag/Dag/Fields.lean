import Dag.Forest

/-! The root pair and the packed prefix encode the ancestor pair.
The word is a mathematical natural number with its exact bit bound. -/
namespace Dag.Compression.Merges
open Finset
noncomputable section
variable {V R : Type*} [Fintype R] {rank : V → ℕ} {ps : List (V × V)}
  (F : Merges R rank ps)

def side (t : ℕ) (r : R) := F.ancestor (direction t) r t
def parentTag (t : ℕ) (r : R) := F.ancestor (direction t) r (t+1)
theorem member (t : ℕ) (r : R) : F.side t r ∈ F.kids t (F.parentTag t r) :=
  mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_univ _,rfl⟩,by rw [parentTag,ancestor];rfl⟩

def field (t : ℕ) (r : R) :=
  ((F.kids t (F.parentTag t r)).equivFin ⟨F.side t r,F.member t r⟩).val

def Fits (H : ℕ) : Prop := ∀ t < H, ∀ p, (F.kids t p).card ≤ 2^(t/2+3)

theorem field_lt {H t : ℕ} (h : F.Fits H) (ht : t < H) (r : R) :
    F.field t r < 2^(t/2+3) :=
  ((F.kids t (F.parentTag t r)).equivFin ⟨F.side t r,F.member t r⟩).isLt.trans_le (h t ht _)

theorem dummy {t} {r : R} (ret : (F.parentTag t r).1 ≠ 0) : F.field t r = 0 := by
  have h := ((F.kids t (F.parentTag t r)).equivFin ⟨F.side t r,F.member t r⟩).isLt
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.trans_le (F.retired_single ret)))

theorem digit_eq {t : ℕ} {r s : R} (p : F.parentTag t r = F.parentTag t s) :
    F.field t r = F.field t s ↔ F.side t r = F.side t s := by
  unfold field
  generalize h1 : F.member t r = e1
  generalize h2 : F.member t s = e2
  clear h1 h2
  revert e1 e2
  rw [p]
  intro a b
  rw [Fin.val_inj,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

theorem undo {r s : R} {t : ℕ} :
    F.pairAt t r = F.pairAt t s ↔
    F.pairAt (t+1) r = F.pairAt (t+1) s ∧ F.field t r = F.field t s := by
  have sideEq {u} (h : F.pairAt u r = F.pairAt u s) (b) :
      F.ancestor b r u = F.ancestor b s u := by
    cases b
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  constructor
  · intro h
    have e := F.forward (Nat.le_succ t) h
    exact ⟨e,(F.digit_eq (sideEq e _)).mpr (sideEq h _)⟩
  rintro ⟨h,e⟩
  have change := (F.digit_eq (sideEq h _)).mp e
  have both (b : Bool) : F.ancestor b r t = F.ancestor b s t := by
    by_cases eq : b = direction t
    · rw [eq];exact change
    have hb := sideEq h b
    simpa only [ancestor,F.unchanged eq] using hb
  exact Prod.ext (both _) (both _)

def word (H : ℕ) (r : R) : ℕ → ℕ
  | 0 => 0
  | d+1 => word H r d * 2^((H-1-d)/2+3) + F.field (H-1-d) r

def bits (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => bits H d + ((H-1-d)/2+3)

theorem split {a b x y B : ℕ} (u : x < B) (v : y < B) :
    a*B+x = b*B+y ↔ a=b ∧ x=y := by
  constructor
  · intro h
    have hp : 0 < B := by omega
    have p := congrArg (· / B) h
    dsimp only at p
    rw [add_comm (a*B),add_comm (b*B),Nat.add_mul_div_right _ _ hp,
      Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt u,Nat.div_eq_of_lt v] at p
    simp only [zero_add] at p
    exact ⟨p,by rw [p] at h;omega⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem prefix_iff {H d : ℕ} (fit : F.Fits H) (le : d ≤ H) (r s : R) :
    (F.pairAt H r,F.word H r d) = (F.pairAt H s,F.word H s d) ↔
      F.pairAt (H-d) r = F.pairAt (H-d) s := by
  induction d with
  | zero => simp [word]
  | succ d ih =>
    have lt : H-1-d < H := by omega
    rw [Prod.mk.injEq,word,word,split (F.field_lt fit lt r) (F.field_lt fit lt s),
      ← and_assoc,← Prod.mk.injEq,ih (by omega),show H-d = H-1-d+1 by omega,
      show H-(d+1) = H-1-d by omega,F.undo (t := H-1-d)]

theorem word_lt {H d : ℕ} (fit : F.Fits H) (le : d ≤ H) (r : R) :
    F.word H r d < 2^bits H d := by
  induction d with
  | zero => simp [word,bits]
  | succ d ih =>
    have x := F.field_lt (t := H-1-d) fit (by omega) r
    rw [word,bits,pow_add 2 (bits H d)]
    have h := Nat.mul_le_mul_right (2^((H-1-d)/2+3)) (Nat.succ_le_of_lt (ih (by omega)))
    rw [Nat.succ_mul] at h
    omega

theorem bits_sum {H d : ℕ} (le : d ≤ H) :
    bits H d + ∑ i ∈ range (H-d), (i/2+3) = ∑ i ∈ range H, (i/2+3) := by
  induction d with
  | zero => simp [bits]
  | succ d ih =>
    have e := ih (by omega)
    rw [show H-d = H-(d+1)+1 by omega,sum_range_succ] at e
    rw [bits,show H-1-d = H-(d+1) by omega]
    omega

theorem total_bits (T : ℕ) : bits (2*T) (2*T) = T*(T+5) := by
  have e := bits_sum (le_refl (2*T))
  simp only [Nat.sub_self,range_zero,sum_empty,add_zero] at e
  rw [e]
  clear e
  induction T with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      show (2*t+1)/2 = t by omega,show (2*t)/2 = t by omega]
    ring
end
end Dag.Compression.Merges
