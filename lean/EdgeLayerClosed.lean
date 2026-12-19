module
public import EdgeCenterClosed
public import EdgeLayerAll
@[expose] public section
namespace PC000657.Edge.Refined

theorem case11323 : CaseBound ⟨3,0,1,1,3,2,3⟩ :=
  layer_case Wing.Layers.Run.verified

theorem counts_after_layers (w3 : Wing.Layers.Hybrid.check panels3 = true) : CountBound :=
  counts_after_center Wing.Layers.Run.verified w3

theorem after_layers (w3 : Wing.Layers.Hybrid.check panels3 = true) :
    Joint (125/31) (Real.log (125/124)/2) :=
  after_center Wing.Layers.Run.verified w3

end PC000657.Edge.Refined
#print axioms PC000657.Edge.Refined.case11323
#print axioms PC000657.Edge.Refined.counts_after_layers
#print axioms PC000657.Edge.Refined.after_layers
