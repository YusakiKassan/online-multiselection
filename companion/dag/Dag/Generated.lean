import Dag.Generation

/-! The generated run satisfies the order, arity and sampling interfaces. -/
namespace Dag.Compression.Build.Run
open Finset
noncomputable section
variable {V R : Type*} {rank : V → ℕ} (p : Run R rank)
  [Fintype R] [DecidableEq V] [Nonempty V]

theorem rule {t} (lt : t < p.H) (i : ℕ) (hi : i ∈ (p.N t).active) :
    p.forest.parent t (direction t) i =
      (p.N t).parent (p.draw t) (draws (t/2)) i := by
  change p.par t (direction t) i = _
  rw [par,step,if_pos rfl,if_pos ⟨lt,hi⟩];rfl

theorem fits : p.forest.Fits p.H := by
  intro t ht
  exact p.forest.arity_of_blocks (p.N t) (p.draw t) (NeZero.pos (draws (t/2)))
    (fun r i e => ((p.state t).live_iff _ _).mpr ⟨r,e⟩) (p.rule ht)

theorem choice {t} (lt : t < p.H) : Choice p.forest t (p.N t) (p.draw t) := by
  classical
  apply choice_of_blocks _ _ (draws (t/2))
  · intro r hr
    obtain ⟨i,j,h,v⟩ := hr
    obtain ⟨hi,hj⟩ := Prod.mk.inj h
    let s := p.state t
    have aux (b : Bool) (a x) (ha : s.own b r = some a) (hx : s.own (!b) r = some x)
        (ok : prefer b (rank (s.key b a)) (rank (s.key (!b) x))) :
        ∃ i ∈ (s.lists rank b).active, ∃ j < (s.lists rank b).degree i,
          p.forest.node t r = pair b i ((s.lists rank b).nbr i j) := by
      have mem : x ∈ s.adj rank b a :=
        mem_filter.mpr ⟨(s.live_iff _ x).mpr ⟨r,hx⟩,⟨r,ha,hx⟩,ok⟩
      obtain ⟨k,hk,e⟩ := (s.in_list rank b a x).mp mem
      refine ⟨a,(s.live_iff _ a).mpr ⟨r,ha⟩,k,hk,?_⟩
      rw [e]
      cases b
      · exact Prod.ext ha hx
      · exact Prod.ext hx ha
    unfold N
    cases direction t
    · exact aux false i j hi hj v
    · exact aux true j i hj hi v
  · exact fun a _ => (p.state t).sorted rank (direction t) a
  · exact p.rule lt
  · intro b k
    change (p.state (t+1)).key _ _ = _
    rw [state,advance]
    simp only [Nat.unpair_pair]
    rfl

theorem root_side (b : Bool) :
    (p.forest.recordsAt p.H b).card ≤ ((p.state p.H).live b).card := by
  apply card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    apply ((p.state p.H).live_iff _ _).mpr
    refine ⟨r,?_⟩
    change p.forest.owner p.H b r = _
    rw [← p.forest.project,Merges.active,if_pos e]
  · intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

theorem per_step (t) : (p.links t).length ≤ (p.N t).active.card :=
  (List.length_filterMap_le _ _).trans (length_toList _).le

theorem log_size : p.log.length ≤ ∑ t ∈ range p.H, (p.N t).active.card := by
  rw [log,List.length_flatMap,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact sum_le_sum fun t _ => p.per_step t

variable [Fintype V]
theorem correct {xs : List V} {es : List (V × V)}
    (q : Run R (fun x => xs.idxOf x)) (h : Extension (records es) xs)
    (he : ∀ e ∈ es, ∃ r, q.input r = e) :
    Correct (records es) xs (select xs es
      (some (q.forest.result q.H (q.forest.roots q.H xs)).toList)) :=
  q.forest.compressed q.H h he
end
end Dag.Compression.Build.Run
