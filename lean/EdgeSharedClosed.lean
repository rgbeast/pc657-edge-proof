module
public import EdgeSharedAll
public import EdgeSingleClosed
public import EdgeIntrinsicTarget
@[expose] public section
namespace PC000657.Edge

theorem Shared.checked : Shared.Test :=
  ⟨_, _, Shared.Run.covered, Shared.Run.verified⟩

theorem Shared.budget_three {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}
    {c : CaseKey} (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v c)
    (key : c = ⟨3,0,1,1,2,3,2⟩ ∨ c = ⟨3,0,1,1,2,2,3⟩ ∨ c = ⟨3,0,1,1,1,3,3⟩) :
    Budget p q v y :=
  Shared.use_layout Shared.checked e ord ne fit key

namespace Refined

theorem counts_after_shared
    (center : Center.check Center.Run.U Center.Run.bs = true)
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.Layers.Hybrid.check panels3 = true) : CountBound := by
  apply counts_dense ⟨_,_,Private.Child.C321.covered,Private.Child.C321.verified⟩
    Shared.checked OneDiag.checked ⟨_,_,Center.Run.covered,center⟩
  intro a ha big
  have ht : book.all (fun t => decide (t.key.k = 1 ∨ t.key.k = 2 ∨ t.key.k = 3)) = true :=
    by decide +kernel
  have h : a.key.k = 1 ∨ a.key.k = 2 ∨ a.key.k = 3 :=
    of_decide_eq_true (List.all_eq_true.mp ht a ha)
  rcases h with h|h|h
  · intro L; exact case_of_entry a ha (singles_verified a ha h)
  · intro L; exact case_of_entry a ha ((checkArity_spec _).mp pairs_complete a ha h)
  have hm : a ∈ denseTriples := List.mem_filter.mpr
    ⟨ha,by rw [Bool.and_eq_true]; exact ⟨by simp [h],big h⟩⟩
  rw [last_two,List.mem_cons,List.mem_singleton] at hm
  rcases hm with rfl|rfl
  · intro L; exact layer_case w2
  intro L; exact hybrid_case w3

theorem after_shared
    (center : Center.check Center.Run.U Center.Run.bs = true)
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.Layers.Hybrid.check panels3 = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_counts (counts_after_shared center w2 w3)

end Refined
end PC000657.Edge
#print axioms PC000657.Edge.Shared.budget_three
#print axioms PC000657.Edge.Refined.counts_after_shared
#print axioms PC000657.Edge.Refined.after_shared
