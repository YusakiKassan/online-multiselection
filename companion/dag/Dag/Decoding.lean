import Dag.Counting
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Theorem 5, decoding. Labels are the original slots. Every swap sends
the label at p to target j, with p ≤ j. The target order need not be monotone. -/
namespace Dag.Decoding
open Equiv Finset

abbrev Record := List (ℕ × ℕ)

def play : Record → Perm ℕ
  | [] => 1
  | (j,p) :: s => swap j p * play s

def Legal (s : Record) := ∀ e ∈ s, e.2 ≤ e.1

theorem play_append (s t : Record) : play (s ++ t) = play s * play t := by
  induction s with
  | nil => simp [play]
  | cons e s ih => rcases e with ⟨j,p⟩; simp [play, ih, mul_assoc]

theorem fixes {j : ℕ} {s : Record} (h : Legal s)
    (hl : ∀ i ∈ s.map Prod.fst, i < j) : play s j = j := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rcases e with ⟨i,q⟩
    have hi : i < j := hl i (by simp)
    have hq : q ≤ i := h (i,q) (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rw [play, Perm.mul_apply, ht]
    exact swap_apply_of_ne_of_ne (by omega) (by omega)

theorem read_target {j p : ℕ} {s t : Record} (ht : play t j = j) :
    play (s ++ (j,p) :: t) j = play s p := by
  rw [play_append, play, Perm.mul_apply, Perm.mul_apply, ht, swap_apply_left]

theorem omit_target {j p x : ℕ} {s t : Record} (hs : play s j = j)
    (ht : play t j = j) (hx : x ≠ j) :
    play (s ++ t) x =
      if play (s ++ (j,p) :: t) x = j then play (s ++ (j,p) :: t) j
      else play (s ++ (j,p) :: t) x := by
  have hne : play t x ≠ j := fun eq => hx ((play t).injective (eq.trans ht.symm))
  rw [read_target ht, play_append, play_append, play, Perm.mul_apply, Perm.mul_apply,
    Perm.mul_apply]
  by_cases he : play t x = p
  · rw [he, swap_apply_right, hs, if_pos rfl]
  · rw [swap_apply_of_ne_of_ne hne he,
      if_neg (fun eq => hne ((play s).injective (eq.trans hs.symm)))]

private theorem factor {j : ℕ} {a b : List ℕ} {r : Record} (hr : Legal r)
    (hm : r.map Prod.fst = a ++ j :: b) (small : ∀ i ∈ a ++ b, i < j) :
    ∃ s p t, r = s ++ (j,p) :: t ∧ s.map Prod.fst = a ∧ t.map Prod.fst = b ∧
      Legal (s ++ t) ∧ play s j = j ∧ play t j = j := by
  obtain ⟨s,u,rfl,es,eu⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨⟨i,p⟩,t,rfl,ei,et⟩ := List.map_eq_cons_iff.mp eu
  change i = j at ei
  subst i
  have hs : Legal s := fun e he => hr e (List.mem_append_left _ he)
  have ht : Legal t := fun e he => hr e (List.mem_append_right _
    (List.mem_cons_of_mem _ he))
  refine ⟨s,p,t,rfl,es,et,fun e he => (List.mem_append.mp he).elim (hs e) (ht e),
    fixes hs ?_, fixes ht ?_⟩
  · rw [es]
    exact fun i hi => small i (List.mem_append_left _ hi)
  · rw [et]
    exact fun i hi => small i (List.mem_append_right _ hi)

private theorem decode_bounded (n : ℕ) {targets : List ℕ} {r r' : Record}
    (distinct : targets.Nodup) (bound : ∀ i ∈ targets, i < n)
    (hr : Legal r) (hr' : Legal r')
    (hm : r.map Prod.fst = targets) (hm' : r'.map Prod.fst = targets)
    (eq : ∀ i ∈ targets, play r i = play r' i) : r = r' := by
  induction n generalizing targets r r' with
  | zero =>
    have he : targets = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun i hi => Nat.not_lt_zero _ (bound i hi))
    simp [he] at hm hm'
    exact hm.trans hm'.symm
  | succ j ih =>
    by_cases h : j ∈ targets
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
      obtain ⟨na,nb,dis⟩ := List.nodup_append.mp distinct
      have ha : j ∉ a := fun hi => dis j hi j (by simp) rfl
      have rem := distinct.erase j
      rw [List.erase_append_right _ ha, List.erase_cons_head] at rem
      have incl : ∀ i ∈ a ++ b, i ∈ a ++ j :: b := by
        intro i hi
        simp only [List.mem_append, List.mem_cons] at hi ⊢
        tauto
      have small : ∀ i ∈ a ++ b, i < j := by
        intro i hi
        have ne : i ≠ j := by
          rintro rfl
          exact (List.mem_append.mp hi).elim ha nb.notMem
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (bound i (incl i hi))) ne
      obtain ⟨s,p,t,rfl,es,et,hl,fs,ft⟩ := factor hr hm small
      obtain ⟨u,q,v,rfl,eu,ev,hl',fu,fv⟩ := factor hr' hm' small
      have ej := eq j (by simp)
      have reduced : s ++ t = u ++ v := by
        refine ih rem small hl hl' (by rw [List.map_append, es, et])
          (by rw [List.map_append, eu, ev]) ?_
        intro i hi
        rw [omit_target (p := p) fs ft (small i hi).ne,
          omit_target (p := q) fu fv (small i hi).ne, ej, eq i (incl i hi)]
      have len : s.length = u.length := by
        simpa using congrArg List.length (es.trans eu.symm)
      obtain ⟨rfl,rfl⟩ := List.append_inj reduced len
      rw [read_target ft, read_target fv] at ej
      rw [(play s).injective ej]
    · exact ih distinct (fun i hi => lt_of_le_of_ne (Nat.le_of_lt_succ (bound i hi))
        (by rintro rfl; contradiction)) hr hr' hm hm' eq

theorem unique {targets : List ℕ} {r r' : Record}
    (distinct : targets.Nodup) (hr : Legal r) (hr' : Legal r')
    (hm : r.map Prod.fst = targets) (hm' : r'.map Prod.fst = targets)
    (eq : ∀ i ∈ targets, play r i = play r' i) : r = r' :=
  decode_bounded (targets.toFinset.sup id + 1) distinct
    (fun _ hi => Nat.lt_succ_of_le (le_sup (f := id) (List.mem_toFinset.mpr hi)))
    hr hr' hm hm' eq
end Dag.Decoding

namespace Dag.Decoding
open Finset
variable {V : Type*} [DecidableEq V]

/-- Width and row of the batch at a zero-based target position. -/
def width : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, i => if i < b then b else width bs (i - b)

def row : List ℕ → List (Finset V) → ℕ → Finset V
  | b :: bs, t :: ts, i => if i < b then t else row bs ts (i-b)
  | _, _, _ => ∅

theorem row_spec {bs : List ℕ} {xs : List V} (hs : bs.sum = xs.length)
    (i : ℕ) (hi : i < xs.length) :
    xs[i] ∈ row bs (cut bs xs) i ∧ (row bs (cut bs xs) i).card ≤ width bs i := by
  induction bs generalizing xs i with
  | nil => simp at hs; omega
  | cons b bs ih =>
    rw [List.sum_cons] at hs
    rw [cut, row, width]
    by_cases h : i < b
    · rw [if_pos h, if_pos h]
      have hl : i < (xs.take b).length := by rw [List.length_take]; omega
      exact ⟨List.mem_toFinset.mpr (by simpa only [List.getElem_take] using
        (List.getElem_mem hl)), (List.toFinset_card_le _).trans (by simp)⟩
    · rw [if_neg h, if_neg h]
      have hh := ih (xs := xs.drop b) (by rw [List.length_drop]; omega) (i-b)
        (by rw [List.length_drop]; omega)
      simpa only [List.getElem_drop, Nat.add_sub_of_le (not_lt.mp h)] using hh

variable [Fintype V] {E : Graph V} {bs : List ℕ} {ref : List V}

/-- Each legal record in R ends in an extension of the original graph.
Only entries at target slots are required to agree with its final labels. -/
theorem records_bound (href : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (targets : List ℕ) (nd : targets.Nodup) (R : Finset Record)
    (properties : ∀ r ∈ R, Legal r ∧ r.map Prod.fst = targets)
    (realized : ∀ r ∈ R, ∃ ys, Extension E ys ∧
      ∀ i ∈ targets, ∃ hi : i < ys.length, ∃ hp : play r i < ref.length, ys[i] = ref[play r i]) :
    R.card ≤ M E bs * ∏ i ∈ targets.toFinset, width bs i := by
  classical
  by_cases hn : R.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let S := targets.toFinset
  let choices := fun (t : List (Finset V)) (i : ℕ) =>
    (row bs t i).image (fun v => ref.idxOf v)
  let codes := fun t => S.pi (β := fun _ => ℕ) (choices t)
  let encode := fun (r : Record) (i : ℕ) (_ : i ∈ S) => play r i
  have maps : Set.MapsTo encode (↑R) (↑((tables E bs).biUnion codes)) := by
    intro r hr
    obtain ⟨ys, hy, f⟩ := realized r hr
    refine mem_biUnion.mpr ⟨cut bs ys, mem_tables.mpr ⟨ys,hy,rfl⟩,
      mem_pi.mpr fun i hi => ?_⟩
    obtain ⟨h, hp, e⟩ := f i (List.mem_toFinset.mp hi)
    refine mem_image.mpr ⟨ys[i], (row_spec (hc.2.trans hy.length.symm) i h).1, ?_⟩
    exact (congrArg (fun x => ref.idxOf x) e).trans (List.idxOf_getElem href.nodup _ hp)
  have inj : Set.InjOn encode (↑R) := by
    intro r hr s hs eq
    obtain ⟨l₁,m₁⟩ := properties r hr
    obtain ⟨l₂,m₂⟩ := properties s hs
    exact unique nd l₁ l₂ m₁ m₂ fun i hi =>
      congrFun (congrFun eq i) (List.mem_toFinset.mpr hi)
  have hcodes (t) (ht : t ∈ tables E bs) : (codes t).card ≤ ∏ i ∈ S, width bs i := by
    obtain ⟨ys, hy, rfl⟩ := mem_tables.mp ht
    unfold codes
    rw [card_pi]
    apply prod_le_prod'
    intro i hi
    apply card_image_le.trans
    by_cases h : i < ys.length
    · exact (row_spec (hc.2.trans hy.length.symm) i h).2
    obtain ⟨r, hr⟩ := hn
    obtain ⟨zs,hz,f⟩ := realized r hr
    obtain ⟨hzi,_⟩ := f i (List.mem_toFinset.mp hi)
    rw [hz.length, ← hy.length] at hzi
    contradiction
  apply (card_le_card_of_injOn encode maps inj).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum hcodes).trans
  simp [M, S]

end Dag.Decoding
