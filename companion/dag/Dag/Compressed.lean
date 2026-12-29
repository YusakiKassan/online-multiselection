import Dag.Stops
import Dag.Construct

/-! Construct the final root chain and discharge the stopping-node
and coverage premises of the earlier compression specifications. -/
namespace Dag.Compression.Merges
open Finset
noncomputable section
variable {V R : Type*} [Fintype R] {rank : V → ℕ} {ps : List (V × V)}
variable (F : Merges R rank ps)

def recordsAt (H : ℕ) (b : Bool) :=
  (F.occurring H b).filter fun x => x.1 = 0

variable [DecidableEq V]
def keysAt (H : ℕ) (b : Bool) :=
  (F.recordsAt H b).image fun x => F.key H b x.2

def roots (H : ℕ) (xs : List V) :=
  xs.filter fun x => decide (x ∈ F.keysAt H false ∪ F.keysAt H true)

theorem roots_bound (H : ℕ) {xs : List V} (nd : xs.Nodup) :
    (F.roots H xs).length ≤ (F.recordsAt H false).card + (F.recordsAt H true).card := by
  have hn : (F.roots H xs).Nodup := nd.filter _
  rw [← List.toFinset_card_of_nodup hn]
  have sub : (F.roots H xs).toFinset ⊆ F.keysAt H false ∪ F.keysAt H true :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

variable [Fintype V] {xs : List V} {es : List (V × V)}

theorem final_keys (h : Extension (records es) xs) (H : ℕ) (r : R) (v : F.valid H r) :
    (F.endpoints (F.stopKey H r)).1 ∈ F.roots H xs ∧
    (F.endpoints (F.stopKey H r)).2 ∈ F.roots H xs := by
  obtain ⟨i,j,e,_⟩ := id v
  have time := (F.root_iff H r).mpr v
  simp only [node,← F.project] at e
  have live (b) (a : ℕ) (eq : active (F.ancestor b r H) = some a) :
      F.key H b (F.ancestor b r H).2 ∈ F.keysAt H b := by
    apply mem_image_of_mem
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ r),?_⟩
    by_contra ne
    simp [active,ne] at eq
  simp only [endpoints,stopKey,time,pairAt,roots,List.mem_filter,decide_eq_true_eq]
  exact ⟨⟨h.mem _,mem_union_left _ (live _ _ (Prod.mk.inj e).1)⟩,
    ⟨h.mem _,mem_union_right _ (live _ _ (Prod.mk.inj e).2)⟩⟩

theorem compressed (G : Merges R (fun x => xs.idxOf x) ps) (H : ℕ)
    (h : Extension (records es) xs) (support : ∀ e ∈ es, ∃ r, G.input r = e) :
    Correct (records es) xs (select xs es (some (G.result H (G.roots H xs)).toList)) := by
  apply select_correct h
  rintro out e
  obtain rfl := Option.some.inj e
  rw [toList_toFinset]
  have sorted : (G.roots H xs).Pairwise fun x y => xs.idxOf x < xs.idxOf y := h.ranked.filter _
  have inj := Scale.Grid.rank_injective h
  refine ⟨G.increasing_result sorted inj _,?_⟩
  intro x y he
  obtain ⟨r,hr⟩ := support _ he
  have p := G.route sorted inj (G.final_keys h H) r
  rw [hr] at p
  exact p
end
end Dag.Compression.Merges
