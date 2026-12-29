import Dag.SwapStep

/-! Whole histories, their observable source labels, and a double count
of possible sources of each selected descendant. -/
namespace Dag.Scale.Grid
open Equiv Finset Decoding
noncomputable section
variable {g : Grid ℕ} {n : ℕ} {R : Graph ℕ}

def options (g : Grid ℕ) (R : Graph ℕ) (r : Record) (i : ℕ) :=
  (g.members (g.key i)).filter fun x => stamp 1 r i ∈ successors R x (g.cell x)

theorem degree_sum (G : Geometry g n R) {r : Record} (leg : Legal r)
    (nd : (r.map Prod.fst).Nodup) (ord : (r.map Prod.fst).Pairwise g.Earlier)
    (slots : (r.map Prod.fst).toFinset = g.T) (k : Key) :
    ∑ i ∈ g.members k, (g.options R r i).card ≤ (g.members k).card * 2^(k.2+1) := by
  let U := g.members k
  let f := fun i x => if stamp 1 r i ∈ successors R x (g.cell x) then 1 else (0 : ℕ)
  have inp (i) (hi : i ∈ U) : i ∈ r.map Prod.fst :=
    List.mem_toFinset.mp (slots.symm ▸ (mem_filter.mp hi).1)
  have inj : Set.InjOn (stamp 1 r) ↑U := by
    intro i hi j hj eq
    exact distinct_stamp leg nd ord (inp i hi) (inp j hj)
      (key_level ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) eq
  calc
    _ = ∑ i ∈ U, ∑ x ∈ U, f i x := by
      refine sum_congr rfl fun i hi => ?_
      rw [options,(mem_filter.mp hi).2,card_filter]
    _ = ∑ x ∈ U, ∑ i ∈ U, f i x := sum_comm
    _ ≤ ∑ _x ∈ U, 2^(k.2+1) := by
      refine sum_le_sum fun x hx => ?_
      unfold f
      rw [← card_filter]
      apply le_trans _ (show (successors R x (g.cell x)).card ≤ 2^(k.2+1) by
        have e : g.bin x = k.2 := congrArg Prod.snd (mem_filter.mp hx).2
        simpa only [e] using G.degree x (mem_filter.mp hx).1)
      exact card_le_card_of_injOn (stamp 1 r) (fun _ h => (mem_filter.mp h).2)
        (inj.mono fun _ h => (mem_filter.mp h).1)
    _ = _ := by simp [U]

theorem build (G : Geometry g n R) {ts : List ℕ} (nd : ts.Nodup)
    (ord : ts.Pairwise g.Earlier) (sub : ∀ i ∈ ts, i ∈ g.T)
    (a : ℕ → ℕ) (ok : ∀ i ∈ ts, a i ∈ g.menu i)
    (alive : ∀ i ∈ ts, a i ∈ ts)
    {σ : Perm ℕ} (start : Ready g n R σ ts) :
    ∃ r : Record, Legal r ∧ r.map Prod.fst = ts ∧ Ready g n R (σ * play r) [] ∧
      ∀ i ∈ ts, before σ r i (a i) ∈ g.members (g.key i) ∧
        stamp σ r i ∈ successors R (before σ r i (a i)) (g.cell (before σ r i (a i))) := by
  induction ts generalizing σ with
  | nil => exact ⟨[],by simp [Legal],rfl,by simpa [play],by simp⟩
  | cons j ts ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp ord
    have sub' : ∀ i ∈ ts, i ∈ g.T := fun i hi => sub i (List.mem_cons_of_mem _ hi)
    have ok' : ∀ i ∈ ts, a i ∈ g.menu i := fun i hi => ok i (List.mem_cons_of_mem _ hi)
    have alive' : ∀ i ∈ ts, a i ∈ ts := by
      intro i hi
      have mem := List.mem_cons.mp (alive i (List.mem_cons_of_mem _ hi))
      apply mem.resolve_left
      intro e
      obtain ⟨h,le⟩ := mem_filter.mp (ok' i hi)
      rw [e] at h le
      have hl := key_level (mem_filter.mp h).2
      have he := first i hi
      unfold Earlier at he
      exact fresh ((show i = j by omega) ▸ hi)
    obtain ⟨p,hp,next,src,dst⟩ := greedy G fresh (sub j (by simp)) sub' first start
      (ok j (by simp)) (alive j (by simp))
    obtain ⟨r,leg,eq,final,reads⟩ := ih nd ord sub' ok' alive' next
    refine ⟨(j,p)::r,?_,by simp [eq],by rw [play,← mul_assoc]; exact final,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hp
      · exact leg _ h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [before,stamp,if_true]
      exact ⟨src,by rw [member_cell src]; exact dst⟩
    · have ne : i ≠ j := fun e => fresh (e ▸ hi)
      simpa only [before,stamp,if_neg ne] using reads i hi

theorem all_histories (G : Geometry g n R) {ts : List ℕ}
    (nd : ts.Nodup) (slots : ts.toFinset = g.T) (ord : ts.Pairwise g.Earlier) :
    ∃ record : g.Input → Record, ∀ h ∈ g.histories,
      Legal (record h) ∧ (record h).map Prod.fst = ts ∧ Ready g n R (play (record h)) [] ∧
      ∀ i ∈ g.T, before 1 (record h) i (g.address h i) ∈ g.options R (record h) i := by
  classical
  have mem (i) : i ∈ ts ↔ i ∈ g.T := by rw [← slots,List.mem_toFinset]
  have init : Ready g n R 1 ts :=
    ⟨fun _ hi => hi,fun _ _ h => G.strict h,
      fun i hi => mem_filter.mpr ⟨(mem i).mp hi,rfl⟩, fun _ _ _ hx => hx⟩
  have gen (h : g.Input) (hh : h ∈ g.histories) := build G nd ord (fun i => (mem i).mp)
    (g.address h) (fun i hi => g.chosen hh i ((mem i).mp hi))
    (fun i hi => (mem _).mpr (mem_filter.mp
      (mem_filter.mp (g.chosen hh i ((mem i).mp hi))).1).1) init
  choose r prop using gen
  refine ⟨fun h => if hh : h ∈ g.histories then r h hh else [],?_⟩
  intro h hh
  simp only [dif_pos hh]
  obtain ⟨leg,eq,endState,reads⟩ := prop h hh
  exact ⟨leg,eq,by simpa only [one_mul] using endState,fun i hi =>
    mem_filter.mpr (reads i ((mem i).mpr hi))⟩
end
end Dag.Scale.Grid
