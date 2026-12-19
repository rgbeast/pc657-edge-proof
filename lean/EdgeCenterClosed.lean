module
public import EdgeCenterAll
public import EdgeSharedClosed
@[expose] public section
namespace PC000657.Edge

theorem Center.checked : Center.Test :=
  ⟨_, _, Center.Run.covered, Center.Run.verified⟩

theorem Center.budget11233 {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v ⟨3,0,1,1,2,3,3⟩) :
    Budget p q v y :=
  Center.use_layout Center.checked e ord ne fit

namespace Refined

theorem counts_after_center
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.Layers.Hybrid.check panels3 = true) : CountBound :=
  counts_after_shared Center.Run.verified w2 w3

theorem after_center
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.Layers.Hybrid.check panels3 = true) :
    Joint (125/31) (Real.log (125/124)/2) := by
  rw [show (125/31 : ℝ) = 4/(124/125) by norm_num]
  exact joint_of_counts (counts_after_center w2 w3)

end Refined
end PC000657.Edge
#print axioms PC000657.Edge.Center.budget11233
#print axioms PC000657.Edge.Refined.counts_after_center
#print axioms PC000657.Edge.Refined.after_center
