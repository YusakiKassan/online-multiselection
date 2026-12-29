import Dag.Histories

/-! Interpret the record on the actual reference extension and obtain
the counting certificate from the local geometry of the marked ranks. -/
namespace Dag.Scale.Grid
open Equiv Relation Finset Decoding
noncomputable section
variable {g : Grid ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {E : Graph V} {ref : List V}

def PathAt (E : Graph V) (ref : List V) (i j : ℕ) : Prop :=
  ∃ x y, ref.idxOf x = i ∧ ref.idxOf y = j ∧ TransGen E x y

theorem rank_injective (h : Extension E ref) :
    Function.Injective (fun x => ref.idxOf x) := by
  intro x y e
  have hx := List.idxOf_lt_length_iff.mpr (h.mem x)
  have hy := List.idxOf_lt_length_iff.mpr (h.mem y)
  have eq : ref[ref.idxOf x] = ref[ref.idxOf y] := by simp only [show ref.idxOf x = ref.idxOf y from e]
  simpa only [List.getElem_idxOf hx,List.getElem_idxOf hy] using eq

theorem actual_order (h : Extension E ref) (σ : Perm ℕ)
    (s : Ready g ref.length (PathAt E ref) σ []) :
    ∃ ys : List V, Extension E ys ∧
      ∀ i < ref.length, ∃ hi : i < ys.length, ∃ hp : σ i < ref.length, ys[i] = ref[σ i] := by
  let f := fun i : Fin ref.length => ref[σ i.val]'(s.bounded _ i.isLt)
  let ys := List.ofFn f
  have len : ys.length = ref.length := List.length_ofFn
  have nth (i : ℕ) (hi : i < ys.length) : ref.idxOf ys[i] = σ i := by
    unfold ys
    rw [List.getElem_ofFn]
    exact List.idxOf_getElem h.nodup _ _
  have nd : ys.Nodup := by
    rw [List.nodup_ofFn]
    intro i j e
    exact Fin.ext (σ.injective ((h.nodup.getElem_inj_iff).mp e))
  have eq : ys.toFinset = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,List.toFinset_card_of_nodup nd,len,h.length]
  have perm : ys.Perm univ.toList := (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
    (by intro x; rw [← List.mem_toFinset,eq,mem_toList])
  have atRank (x : V) : σ (ys.idxOf x) = ref.idxOf x := by
    have hx := List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (mem_toList.mpr (mem_univ x)))
    rw [← nth _ hx,List.getElem_idxOf hx]
  refine ⟨ys,⟨perm,?_⟩,fun i hi => ⟨by omega,s.bounded _ hi,?_⟩⟩
  · intro x y e
    exact s.order _ _ ⟨x,y,(atRank x).symm,(atRank y).symm,.single e⟩
  · unfold ys
    rw [List.getElem_ofFn]

theorem encoding_exists (h : Extension E ref) (G : Geometry g ref.length (PathAt E ref)) :
    Nonempty (g.Encoding E ref) := by
  obtain ⟨ts,nd,slots,ord⟩ := g.schedule_exists
  obtain ⟨r,hr⟩ := all_histories G nd slots ord
  refine ⟨{
    targets := ts
    nodup := nd
    slots := slots
    record := r
    allowed := fun a ha => ⟨(hr a ha).1,(hr a ha).2.1⟩
    realized := ?_
    options := g.options (PathAt E ref)
    pick := fun a i => before 1 (r a) i (g.address a i)
    pick_mem := fun a ha => (hr a ha).2.2.2
    recover := ?_
    degree := ?_ }⟩
  · intro a ha
    obtain ⟨ys,he,nth⟩ := actual_order h _ (hr a ha).2.2.1
    exact ⟨ys,he,fun i hi => nth i (G.real i (slots ▸ List.mem_toFinset.mpr hi))⟩
  · intro a ha b hb e he
    apply g.addresses_injective ha hb
    intro i hi
    have hp := he i hi
    rw [e] at hp
    exact (before 1 (r b) i).injective hp
  · intro a ha k _
    obtain ⟨leg,eq,_⟩ := hr a ha
    exact degree_sum G leg (eq.symm ▸ nd) (eq.symm ▸ ord) (by rw [eq,slots]) k

def near (E : Graph V) (ref : List V) (i d : ℕ) := by
  classical
  exact (range (i+d)).filter (PathAt E ref i)

/-- Distance to the last predecessor is expressed without indexing a sentinel.
The second hypothesis counts strict successors before i+d. -/
structure Radii (E : Graph V) (ref : List V) (A : Finset ℕ) (d K : ℕ → ℕ) : Prop where
  real : ∀ i ∈ A, i < ref.length
  left : ∀ i ∈ A, 1 ≤ d i ∧ d i ≤ i+1 ∧ ∀ p, PathAt E ref p i → p + d i ≤ i
  right : ∀ i ∈ A, (near E ref i (d i)).card ≤ K i

structure ScaleData (g : Grid ℕ) (d K : ℕ → ℕ) : Prop where
  convex : ∀ j ∈ g.T, ∀ i ∈ g.cell j, ∀ a, i ≤ a → a ≤ j → a ∈ g.cell j
  span : ∀ j ∈ g.T, ∀ i ∈ g.cell j, i < j + d j ∧ j < i + d j
  len : ∀ i ∈ g.T, d i ≤ 2*(g.cell i).card
  bin : ∀ i ∈ g.T, 2^(g.bin i) ≤ 1+K i ∧ 1+K i < 2^(g.bin i+1)

theorem geometry (h : Extension E ref) {A : Finset ℕ} {d K : ℕ → ℕ}
    (rad : Radii E ref A d K) (sub : g.T ⊆ A) (data : ScaleData g d K) :
    Geometry g ref.length (PathAt E ref) where
  strict := by rintro _ _ ⟨x,y,rfl,rfl,r⟩; exact h.path r
  trans := by
    rintro _ _ _ ⟨x,y,rfl,rfl,r⟩ ⟨z,w,e,rfl,s⟩
    obtain rfl := rank_injective h e
    exact ⟨x,w,rfl,rfl,r.trans s⟩
  real := fun i hi => rad.real i (sub hi)
  convex := data.convex
  minimal := fun i hi j hj e =>
    (data.span i hi j hj).2.not_ge ((rad.left i (sub hi)).2.2 j e)
  degree := by
    classical
    intro i hi
    have sub' : successors (PathAt E ref) i (g.cell i) ⊆ insert i (near E ref i (d i)) := by
      intro x hx
      obtain ⟨hx,r⟩ := mem_filter.mp hx
      exact mem_insert.mpr (r.imp Eq.symm fun e =>
        mem_filter.mpr ⟨mem_range.mpr (data.span i hi x hx).1,e⟩)
    have count := (card_le_card sub').trans (card_insert_le _ _)
    have bound := rad.right i (sub hi)
    have bin := (data.bin i hi).2
    omega
end
end Dag.Scale.Grid
