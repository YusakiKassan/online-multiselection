import Dag.Cover
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Alternating parent maps. Side false is the left (tail) forest, side true
the right (head) forest. Cluster identities need not be unique by key. -/
namespace Dag.Compression
open Finset
variable {V R : Type*} {rank : V → ℕ} {ps : List (V × V)}

theorem Climb.prepend {x y z : V} (h : Climb ps y z) (e : x = y ∨ (x,y) ∈ ps) :
    Climb ps x z := by
  induction h with
  | base => exact .next .base e
  | next _ step ih => exact .next ih step

abbrev Node := Option ℕ × Option ℕ
def direction (t : ℕ) : Bool := decide (t % 2 = 1)

structure Merges (R : Type*) (rank : V → ℕ) (ps : List (V × V)) where
  input : R → V × V
  owner : ℕ → Bool → R → Option ℕ
  key : ℕ → Bool → ℕ → V
  parent : ℕ → Bool → ℕ → Option ℕ
  initial : ∀ r b, ∃ i, owner 0 b r = some i ∧
    key 0 b i = if b then (input r).2 else (input r).1
  increasing : ∀ r, rank (input r).1 < rank (input r).2
  evolve : ∀ t b r, owner (t+1) b r = (owner t b r).bind (parent t b)
  fixed : ∀ t b i, b ≠ direction t →
    parent t b i = some i ∧ key (t+1) b i = key t b i
  emitted : ∀ t b i j, b = direction t → parent t b i = some j →
    key t b i = key (t+1) b j ∨
    (if b then (key (t+1) b j, key t b i) else (key t b i, key (t+1) b j)) ∈ ps
  strict : ∀ x y, (x,y) ∈ ps → rank x < rank y

namespace Merges
variable (F : Merges R rank ps)

def node (t : ℕ) (r : R) : Node := (F.owner t false r, F.owner t true r)
def valid (t : ℕ) (r : R) : Prop :=
  ∃ i j, F.node t r = (some i, some j) ∧ rank (F.key t false i) ≤ rank (F.key t true j)
def loss (t : ℕ) (r : R) := F.valid t r ∧ ¬ F.valid (t+1) r

theorem step {t b i j} (h : F.parent t b i = some j) :
    F.key t b i = F.key (t+1) b j ∨
    (if b then (F.key (t+1) b j,F.key t b i) else (F.key t b i,F.key (t+1) b j)) ∈ ps := by
  by_cases eq : b = direction t
  · exact F.emitted _ _ _ _ eq h
  obtain ⟨hi,he⟩ := F.fixed t b i eq
  have : i = j := Option.some.inj (hi.symm.trans h)
  subst j
  exact .inl he.symm

theorem valid_zero (r : R) : F.valid 0 r := by
  obtain ⟨i,hi,ei⟩ := F.initial r false
  obtain ⟨j,hj,ej⟩ := F.initial r true
  exact ⟨i,j,Prod.ext hi hj,by simpa [ei,ej] using (F.increasing r).le⟩

theorem back {r : R} {t : ℕ} (h : F.valid (t+1) r) : F.valid t r := by
  obtain ⟨i,j,hij,hle⟩ := h
  obtain ⟨hi,hj⟩ := Prod.mk.inj hij
  rw [F.evolve] at hi hj
  obtain ⟨a,ha,pa⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨b,hb,pb⟩ := Option.bind_eq_some_iff.mp hj
  refine ⟨a,b,Prod.ext ha hb,le_trans ?_ (le_trans hle ?_)⟩
  · rcases F.step pa with e | e
    · exact le_of_eq (congrArg rank e)
    · exact (F.strict _ _ e).le
  · rcases F.step pb with e | e
    · exact le_of_eq (congrArg rank e.symm)
    · exact (F.strict _ _ e).le

theorem initial_segment {r : R} {s t : ℕ} (le : s ≤ t) (h : F.valid t r) :
    F.valid s r := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (F.back h)

theorem loss_unique {r : R} {s t : ℕ} (hs : F.loss s r) (ht : F.loss t r) : s = t := by
  rcases lt_trichotomy s t with l | e | l
  · exact (hs.2 (F.initial_segment l ht.1)).elim
  · exact e
  · exact (ht.2 (F.initial_segment l hs.1)).elim

theorem paths {t : ℕ} {r : R} {i j : ℕ} (h : F.node t r = (some i,some j)) :
    Climb ps (F.input r).1 (F.key t false i) ∧ Climb ps (F.key t true j) (F.input r).2 := by
  induction t generalizing i j with
  | zero =>
    obtain ⟨a,ha,ea⟩ := F.initial r false
    obtain ⟨b,hb,eb⟩ := F.initial r true
    obtain ⟨e1,e2⟩ := Prod.mk.inj h
    have : i = a := Option.some.inj (e1.symm.trans ha)
    have : j = b := Option.some.inj (e2.symm.trans hb)
    subst i j
    simp only [ea,eb,Bool.false_eq_true,↓reduceIte]
    exact ⟨.base,.base⟩
  | succ t ih =>
    obtain ⟨hi,hj⟩ := Prod.mk.inj h
    rw [F.evolve] at hi hj
    obtain ⟨a,ha,pa⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨b,hb,pb⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨left,right⟩ := ih (i := a) (j := b) (Prod.ext ha hb)
    exact ⟨.next left (F.step pa), right.prepend ((F.step pb).imp Eq.symm id)⟩

theorem future {t : ℕ} {r r' : R} (h : F.node t r = F.node t r') :
    F.node (t+1) r = F.node (t+1) r' := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  simp only [node,F.evolve,ha,hb]

theorem same_loss {t : ℕ} {r r' : R} (h : F.node t r = F.node t r') :
    F.loss t r ↔ F.loss t r' := by
  simp only [loss,valid,h,F.future h]

/-- The stopping traversal records its time and supporting input for each
descendant record. It does not have to provide the two paths. -/
def Supports (roots : List V) : Plan V → Prop
  | .split l r => Supports roots l ∧ Supports roots r
  | .stop root a b es => rank a ≤ rank b ∧ (root = true → a ∈ roots ∧ b ∈ roots) ∧
    ∀ x y, (x,y) ∈ es → ∃ r t i j, F.input r = (x,y) ∧ F.node t r = (some i,some j) ∧
      F.key t false i = a ∧ F.key t true j = b

theorem plan_valid {roots : List V} {p : Plan V} (h : F.Supports roots p) :
    p.Valid rank ps roots := by
  induction p with
  | split l r hl hr => exact ⟨hl h.1,hr h.2⟩
  | stop root a b es =>
    refine ⟨h.1,h.2.1,?_⟩
    intro x y e
    obtain ⟨r,t,i,j,hi,hij,rfl,rfl⟩ := h.2.2 x y e
    simpa only [hi] using F.paths hij

end Merges

theorem alternating_correct [DecidableEq V] [Fintype V] {xs : List V}
    (F : Merges R (fun x => xs.idxOf x) ps) {roots : List V} {p : Plan V}
    (he : Extension (records p.input) xs)
    (hc : F.Supports roots p)
    (sorted : roots.Pairwise fun a b => xs.idxOf a < xs.idxOf b) :
    Correct (records p.input) xs (select xs p.input (some (p.output ps roots))) :=
  compressed_correct he (F.plan_valid hc) sorted F.strict
end Dag.Compression

namespace Dag.Compression.Merges
open Finset
variable {V R : Type*} {rank : V → ℕ} {ps : List (V × V)}
  {F : Merges R rank ps} {q H : ℕ}

/-- A compressed arc has retained endpoints and only unary, suppressed
nodes in its interior. Node identity is the pair of old clusters. -/
structure Arcs (F : Merges R rank ps) (q H : ℕ) where
  witness : Fin q → R
  lo : Fin q → ℕ
  hi : Fin q → ℕ
  retained : ℕ → Node → Prop
  ordered : ∀ i, lo i < hi i
  limit : ∀ i, hi i ≤ H
  start : ∀ i, F.valid (lo i) (witness i)
  finish : ∀ i, ¬ F.valid (hi i) (witness i)
  keep : ∀ i, retained (lo i) (F.node (lo i) (witness i))
  hidden : ∀ i t, lo i < t → t < hi i → ¬ retained t (F.node t (witness i))
  unary : ∀ t r s, F.node (t+1) r = F.node (t+1) s →
    ¬ retained (t+1) (F.node (t+1) r) → F.node t r = F.node t s
  distinct : ∀ i j, lo i = lo j → F.node (lo i) (witness i) = F.node (lo j) (witness j) → i = j

namespace Arcs
variable (A : F.Arcs q H)

theorem crossing (i : Fin q) : ∃ t, A.lo i ≤ t ∧ t < A.hi i ∧ F.loss t (A.witness i) := by
  by_contra! hn
  apply A.finish i
  have aux : ∀ t, A.lo i ≤ t → t ≤ A.hi i → F.valid t (A.witness i) := by
    intro t hl
    induction hl with
    | refl => exact fun _ => A.start i
    | @step t ht ih =>
      intro hl
      by_contra h
      exact hn t ht hl ⟨ih (by omega),h⟩
  exact aux _ (A.ordered i).le le_rfl

/-- Two different stops cannot share an original arc. Trace backwards
until a retained node is reached. -/
theorem separate (i j : Fin q) (t : ℕ) (li : A.lo i ≤ t) (lj : A.lo j ≤ t)
    (hi : t < A.hi i) (hj : t < A.hi j)
    (eq : F.node t (A.witness i) = F.node t (A.witness j)) : i = j := by
  induction t with
  | zero =>
    have ei : A.lo i = 0 := by omega
    have ej : A.lo j = 0 := by omega
    exact A.distinct i j (by omega) (by rw [ei,ej]; exact eq)
  | succ t ih =>
    rcases li.eq_or_lt with ei | ei
    · have h := A.keep i
      rw [ei,eq] at h
      have ej := lj.eq_or_lt.resolve_right (fun l => A.hidden j _ l hj h)
      exact A.distinct i j (by omega) (by rw [ei,ej]; exact eq)
    rcases lj.eq_or_lt with ej | ej
    · have h := A.keep j
      rw [ej,← eq] at h
      exact (A.hidden i _ ei hi h).elim
    exact ih (by omega) (by omega) (by omega) (by omega)
      (A.unary t _ _ eq (A.hidden i _ ei hi))

end Arcs

noncomputable def losses [Fintype R] (F : Merges R rank ps) (t : ℕ) : Finset Node := by
  classical
  exact (univ.filter (F.loss t)).image (F.node t)

theorem Arcs.loss_injection [Fintype R] (A : F.Arcs q H) :
    q ≤ ∑ t ∈ range H, (F.losses t).card := by
  classical
  choose step hl hh hc using A.crossing
  let target := fun t => (F.losses t).image (fun z => (t,z))
  let send := fun i => (step i, F.node (step i) (A.witness i))
  have maps : Set.MapsTo send (↑(univ : Finset (Fin q))) (↑((range H).biUnion target)) := by
    intro i _
    exact mem_biUnion.mpr ⟨_,mem_range.mpr ((hh i).trans_le (A.limit i)),
      mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hc i⟩,rfl⟩,rfl⟩⟩
  have inj : Function.Injective send := by
    intro i j eq
    obtain ⟨et,ez⟩ := Prod.mk.inj eq
    rw [← et] at ez
    exact A.separate i j (step i) (hl i) (by rw [et]; exact hl j)
      (hh i) (by rw [et]; exact hh j) ez
  have h := (card_le_card_of_injOn send maps inj.injOn).trans card_biUnion_le
  rw [card_univ,Fintype.card_fin] at h
  exact h.trans (sum_le_sum fun _ _ => card_image_le)

theorem output_size [Fintype R] [DecidableEq V] (p : Plan V) (roots : List V)
    (A : F.Arcs p.stops H) :
    (p.output ps roots).length ≤ ps.length + (roots.length-1) +
      ∑ t ∈ range H, (F.losses t).card :=
  (p.output_bound _ _).trans (Nat.add_le_add_left A.loss_injection _)
end Dag.Compression.Merges
