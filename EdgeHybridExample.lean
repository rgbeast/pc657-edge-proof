module
public import EdgeHybridTarget
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Hybrid
open Refined (panels3)

-- Both layers have high colors 0 and 1. Both diagonal masks are {0,2,3}.
set_option maxHeartbeats 80000000 in
theorem fallback_example :
    Private.sorted (column3 3 3 13 13 135713) = true ∧
    good panels3 135713 13 13 (layer 3) (layer 3) = false ∧
    (originals 3).length = 5 ∧
    test panels3 3 13 135713 3 13 = true := by decide +kernel

end PC000657.Edge.Wing.Layers.Hybrid
#print axioms PC000657.Edge.Wing.Layers.Hybrid.fallback_example
