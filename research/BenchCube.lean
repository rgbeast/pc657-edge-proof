module
public import EdgeKernelTarget
public import EdgeCubeWing
@[expose] public section
namespace PC000657.Edge.Wing
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false
set_option profiler true

-- Identical propositions, alternating the order of the evaluators.
theorem oldA : Private.triples.all (core 3 170 Refined.panels3 279569 7 70178 148513) = true :=
  by apply natCore_sound; decide +kernel
theorem newA : Private.triples.all (core 3 170 Refined.panels3 279569 7 70178 148513) = true :=
  by apply cubeCore_sound (b := 7) (by decide); decide +kernel
theorem newB : Private.triples.all (core 3 170 Refined.panels3 279569 7 70178 148498) = true :=
  by apply cubeCore_sound (b := 7) (by decide); decide +kernel
theorem oldB : Private.triples.all (core 3 170 Refined.panels3 279569 7 70178 148498) = true :=
  by apply natCore_sound; decide +kernel
end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.newA
#print axioms PC000657.Edge.Wing.newB
