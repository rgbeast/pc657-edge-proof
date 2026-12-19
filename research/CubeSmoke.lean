module
public import EdgeCubeTests
public import EdgeKernelTarget
@[expose] public section
namespace PC000657.Edge
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false
set_option profiler true

theorem trialShared : Private.triples.all (Shared.test Shared.Run.U Shared.Run.bs 7 15 7 7) = true := by
  apply NatCube.shared_sound (a := 7) (by decide)
  decide +kernel

theorem trialCenter : Private.triples.all (Center.test Center.Run.U Center.Run.bs 7 3 7 7) = true := by
  apply NatCube.center_sound (a := 7) (by decide)
  decide +kernel

theorem trialSingle : Private.pairs.all (OneDiag.test OneDiag.Run.U OneDiag.Run.bs 15 7 3 7) = true := by
  apply NatCube.single_sound (a := 7) (by decide)
  decide +kernel

end PC000657.Edge
#print axioms PC000657.Edge.trialShared
#print axioms PC000657.Edge.trialCenter
#print axioms PC000657.Edge.trialSingle
