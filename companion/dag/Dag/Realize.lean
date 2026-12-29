import Dag.Transfer
import Dag.Intervals

/-! A direct transfer construction for minimal sources. Fill slots from
right to left with maximal elements. A reserved source can only be removed
on its own turn. -/
namespace Dag.Scale
open Finset Relation Intervals Decoding
noncomputable section

variable {V : Type*} [DecidableEq V] {E : Graph V}
  {a : ℕ} {rank : V → ℕ} {src : Fin a → V} {pos : Fin a → ℕ}

theorem realize (order : ∀ x y, E x y → rank x < rank y)
    (hs : Function.Injective src) (hp : Function.Injective pos)
    (S : Finset V) (A : Finset (Fin a))
    (members : ∀ i ∈ A, src i ∈ S) (rangeP : ∀ i ∈ A, pos i < S.card)
    (minimal : ∀ i ∈ A, ∀ x ∈ S, ¬ TransGen E x (src i)) :
    ∃ ys : List V, ys.Nodup ∧ ys.toFinset = S ∧ Ordered E ys ∧
      ∀ i ∈ A, ∃ hi : pos i < ys.length, ReflTransGen E (src i) ys[pos i] := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hS
    · refine ⟨[],by simp,by simp [e],by simp [Ordered],fun i hi => ?_⟩
      have := members i hi
      simp [e] at this
    let last := S.card-1
    let B := A.filter fun i => pos i < last
    have card : B.card ≤ last := by
      rw [← card_image_of_injective B hp]
      exact (card_le_card (show B.image pos ⊆ range last from
        image_subset_iff.mpr fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq
          (card_range last)
    have last_eq : last+1 = S.card := Nat.sub_add_cancel (card_pos.mpr hS)
    have candidate : ∃ x ∈ S, x ∉ B.image src ∧ ∀ i ∈ A, pos i = last → src i = x := by
      by_cases e : ∃ i ∈ A, pos i = last
      · obtain ⟨j,hj,ej⟩ := e
        refine ⟨src j,members j hj,?_,fun i _ eq => congrArg src (hp (eq.trans ej.symm))⟩
        intro hj'
        obtain ⟨k,hk,hkj⟩ := mem_image.mp hj'
        exact (mem_filter.mp hk).2.ne ((congrArg pos (hs hkj)).trans ej)
      · have c := (card_image_le (s := B) (f := src)).trans card
        obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
          (show (B.image src).card < S.card by omega)
        exact ⟨x,hx,hx',fun i hi eq => (e ⟨i,hi,eq⟩).elim⟩
    obtain ⟨x,hx,avoid,fixed⟩ := candidate
    obtain ⟨y,hy,hymax⟩ := exists_max_image (S.filter fun z => ReflTransGen E x z) rank
      ⟨x,mem_filter.mpr ⟨hx,.refl⟩⟩
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    have maximal : ∀ z ∈ S, ¬ E y z := fun z hz e =>
      (order y z e).not_ge (hymax z (mem_filter.mpr ⟨hz,hxy.tail e⟩))
    have size : (S.erase y).card = last := by have := card_erase_add_one hyS; omega
    have reserve : ∀ i ∈ B, src i ∈ S.erase y := by
      intro i hi
      have hi' := (mem_filter.mp hi).1
      refine mem_erase.mpr ⟨?_,members i hi'⟩
      intro eq
      rcases reflTransGen_iff_eq_or_transGen.mp hxy with h | h
      · exact avoid (mem_image.mpr ⟨i,hi,eq.trans h⟩)
      · exact minimal i hi' x hx (eq.symm ▸ h)
    obtain ⟨zs,hz,ez,oz,tz⟩ := ih _ (erase_ssubset hyS) B reserve
      (fun i hi => size.symm ▸ (mem_filter.mp hi).2)
      (fun i hi z hzi => minimal i (mem_filter.mp hi).1 z (mem_of_mem_erase hzi))
    have mem (z) (hz' : z ∈ zs) : z ∈ S.erase y := ez ▸ List.mem_toFinset.mpr hz'
    have len : zs.length = last := by rw [← List.toFinset_card_of_nodup hz,ez,size]
    refine ⟨zs ++ [y],List.nodup_append.mpr ⟨hz,by simp,?_⟩,?_,
      List.pairwise_append.mpr ⟨oz,by simp,?_⟩,?_⟩
    · intro z hz' t ht
      rw [List.mem_singleton.mp ht]
      exact (mem_erase.mp (mem z hz')).1
    · simp [ez,insert_erase hyS]
    · intro z hz' t ht
      rw [List.mem_singleton.mp ht]
      exact maximal z (mem_of_mem_erase (mem z hz'))
    · intro i hi
      have hlt := rangeP i hi
      refine ⟨by simp [len,last_eq,hlt],?_⟩
      by_cases lt : pos i < last
      · obtain ⟨h,he⟩ := tz i (mem_filter.mpr ⟨hi,lt⟩)
        rw [List.getElem_append_left h]
        exact he
      · have eq : pos i = last := by omega
        rw [List.getElem_append_right (by omega), fixed i hi eq]
        simpa [eq,len] using hxy

def future (E : Graph V) (S : Finset V) (x : V) : Finset V := by
  classical
  exact S.filter fun y => ReflTransGen E x y

theorem transfer_local {xs : List V} {bs : List ℕ} {m w N : ℕ}
    (order : ∀ x y, E x y → rank x < rank y) (hn : xs.Nodup)
    (sum : bs.sum = xs.length)
    (ha : 0 < a) (hs : Function.Injective src) (hp : Function.Injective pos)
    (members : ∀ i, src i ∈ xs) (rangeP : ∀ i, pos i < xs.length)
    (minimal : ∀ i, ∀ x ∈ xs, ¬ TransGen E x (src i))
    (out : ∀ i, (future E xs.toFinset (src i)).card ≤ 2^m)
    (bw : ∀ i, width bs (pos i) ≤ w) (size : w * 2^(4*m) ≤ 2*N) :
    (a:ℝ) * (3*m - Real.logb 2 (2 * Real.exp 1 * N / a)) ≤
      Real.logb 2 (localTables E bs xs).card := by
  classical
  have choose_order (p : Assignment a) :
      ∃ ys : List V, ys.Perm xs ∧ Ordered E ys ∧
        ∀ i, ∃ hi : pos (p i) < ys.length, ReflTransGen E (src i) ys[pos (p i)] := by
    obtain ⟨ys,ny,eq,oy,f⟩ := realize order hs (hp.comp p.injective) xs.toFinset univ
      (fun i _ => List.mem_toFinset.mpr (members i))
      (by intro i _; rw [List.toFinset_card_of_nodup hn]; exact rangeP _)
      (fun i _ x hx => minimal i x (List.mem_toFinset.mp hx))
    refine ⟨ys,(List.perm_ext_iff_of_nodup ny hn).mpr ?_,oy,fun i => f i (mem_univ _)⟩
    intro x
    rw [← List.mem_toFinset, eq, List.mem_toFinset]
  choose ys prop using choose_order
  have hi (p : Assignment a) (i) : pos i < (ys p).length :=
    (prop p).1.length_eq.symm ▸ rangeP i
  let c : Transfer V (↥(localTables E bs xs)) a := {
    output := fun p => ⟨cut bs (ys p),mem_local.mpr ⟨_,(prop p).1,(prop p).2.1,rfl⟩⟩
    seat := fun p i => (ys p)[pos i]'(hi p i)
    distinct := by
      intro p i j eq
      exact hp (((prop p).1.nodup_iff.mpr hn).getElem_inj_iff.mp eq)
    descendants := fun i => future E xs.toFinset (src i)
    forward := by
      intro p i
      obtain ⟨_,he⟩ := (prop p).2.2 i
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((prop p).1.mem_iff.mp
        (List.getElem_mem (hi p (p i)))),he⟩
    row := fun t i => row bs t.val (pos i)
    belongs := fun p i => (row_spec (sum.trans (prop p).1.length_eq.symm) _ (hi p i)).1 }
  have hw : ∀ t i, (c.row t i).card ≤ w := by
    rintro ⟨t,ht⟩ i
    obtain ⟨zs,hz,_,rfl⟩ := mem_local.mp ht
    have h : pos i < zs.length := hz.length_eq.symm ▸ rangeP i
    exact (row_spec (sum.trans hz.length_eq.symm) _ h).2.trans (bw i)
  simpa using c.cost ha out hw size
end
end Dag.Scale

namespace Dag.Scale.Grid
open Relation Finset Intervals Decoding Real
noncomputable section
variable {V : Type*} [DecidableEq V] {E : Graph V} {g : Grid ℕ}

/-- Rank-to-label and rank-to-local-slot maps, needed only on the indicated marks.
The local batch list has been clipped at the two interval boundaries. -/
structure Blocks (g : Grid ℕ) (E : Graph V) where
  labels : Finset ℕ → List V
  sizes : Finset ℕ → List ℕ
  sorted : ∀ I ∈ g.cells, Ordered E (labels I)
  nodup : ∀ I ∈ g.cells, (labels I).Nodup
  sum : ∀ I ∈ g.cells, (sizes I).sum = (labels I).length
  source : ∀ I m, ↥(g.above m I) ↪ V
  target : ∀ I m, ↥(g.below m I) ↪ ℕ
  mem : ∀ I ∈ g.cells, ∀ m i, source I m i ∈ labels I
  fits : ∀ I ∈ g.cells, ∀ m i, target I m i < (labels I).length
  minimal : ∀ I ∈ g.cells, ∀ m i, ∀ x ∈ labels I, ¬ TransGen E x (source I m i)
  successors : ∀ I ∈ g.cells, ∀ m i,
    (future E (labels I).toFinset (source I m i)).card ≤ 2^m
  narrow : ∀ I ∈ g.cells, ∀ m i,
    width (sizes I) (target I m i) * 2^(4*m) ≤ 2*I.card

def Blocks.price (b : g.Blocks E) (I : Finset ℕ) :=
  logb 2 (localTables E (b.sizes I) (b.labels I)).card

def Blocks.prices (b : g.Blocks E) {L : ℝ} {rank : V → ℕ}
    (order : ∀ x y, E x y → rank x < rank y)
    (total : ∀ s ⊆ g.cells, (↑s : Set (Finset ℕ)).PairwiseDisjoint id →
      ∑ I ∈ s, b.price I ≤ L) : g.Prices L where
  cost := fun I => if I ∈ g.cells then b.price I else 0
  nonneg := by
    intro I
    split
    · rename_i hi
      apply logb_nonneg (by norm_num)
      exact_mod_cast (show 1 ≤ _ from local_pos (b.sorted I hi) (b.sizes I))
    · exact le_rfl
  total := by
    intro s hs hd
    apply le_trans _ (total s hs hd)
    exact sum_le_sum fun I hi => le_of_eq (if_pos (hs hi))
  transfer := by
    intro I hi m a _ ha ha₁ ha₂
    rw [if_pos hi]
    let f := (Fin.castLEEmb ha₁).trans ((g.above m I).equivFin.symm.toEmbedding)
    let t := (Fin.castLEEmb ha₂).trans ((g.below m I).equivFin.symm.toEmbedding)
    exact transfer_local order (b.nodup I hi) (b.sum I hi) ha
      (src := fun i => b.source I m (f i)) (pos := fun i => b.target I m (t i))
      ((b.source I m).injective.comp f.injective) ((b.target I m).injective.comp t.injective)
      (fun i => b.mem I hi m (f i)) (fun i => b.fits I hi m (t i))
      (fun i => b.minimal I hi m (f i)) (fun i => b.successors I hi m (f i))
      (fun i => (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(4*m))).mpr
        (b.narrow I hi m (t i))) (Nat.div_mul_le_self _ _)
end
end Dag.Scale.Grid

namespace Dag.Scale.Grid
open Finset Real Decoding
variable {g : Grid ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {E : Graph V} {ref : List V} {bs : List ℕ}

theorem joint_from_blocks (h : Extension E ref) (hc : Composition (Fintype.card V) bs)
    (hn : 0 < Fintype.card V) (ht : g.T.card ≤ Fintype.card V)
    (pad : g.axis.card ≤ 2 * Fintype.card V)
    (A : Finset ℕ) (d K : ℕ → ℕ) (bw : ∀ i ∈ A, 0 < width bs i)
    (marks : g.T = A.filter fun i => width bs i * (1+K i) < d i)
    (len : ∀ i ∈ g.T, d i ≤ 2*(g.cell i).card)
    (bin : ∀ i ∈ g.T, (g.bin i:ℝ) ≤ logb 2 ((1+K i:ℕ):ℝ))
    (c : g.Encoding E ref) (b : g.Blocks E)
    (total : ∀ s ⊆ g.cells, (↑s : Set (Finset ℕ)).PairwiseDisjoint id →
      ∑ I ∈ s, b.price I ≤ L E bs)
    (q : ℕ → ℝ) (bins : ∀ x ∈ g.T, (g.bin x:ℝ) ≤ q x)
    (tail : ∀ m : ℕ, 24 ≤ m →
      ((g.T.filter fun x => (m:ℝ) ≤ q x).card : ℝ) ≤
        32*L E bs/m + 2*Fintype.card V*(2:ℝ)^(-((m:ℝ)/2))) :
    let S := ∑ i ∈ A, charge (d i) (width bs i) (K i)
    let n := (Fintype.card V:ℝ)
    S ≤ L E bs + 2*n*logb 2 (1+L E bs/n) + 37*n ∧ S ≤ 4*L E bs + 37*n :=
  joint_bound h hc hn ht pad A d K bw marks len bin c
    (g.weak_of_tail (Nat.cast_pos.mpr hn) q bins tail)
    (b.prices (rank := fun x => ref.idxOf x) h.2 total)
end Dag.Scale.Grid
