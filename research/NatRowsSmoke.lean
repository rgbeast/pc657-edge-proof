module
public import EdgeNatRows
public import EdgeKernelTarget
@[expose] public section
namespace PC000657.Edge
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem trialShared : Private.triples.all (Shared.test Shared.Run.U Shared.Run.bs 7 15 7 7) = true := by
  unfold Shared.test
  apply NatScore.all_sound
  decide +kernel

theorem trialCenter : Private.triples.all (Center.test Center.Run.U Center.Run.bs 7 3 7 7) = true := by
  unfold Center.test
  apply NatScore.all_sound
  decide +kernel

theorem trialSingle : Private.pairs.all (OneDiag.test OneDiag.Run.U OneDiag.Run.bs 15 7 3 7) = true := by
  unfold OneDiag.test
  apply NatScore.all_sound
  decide +kernel

end PC000657.Edge
#print axioms PC000657.Edge.trialShared
#print axioms PC000657.Edge.trialCenter
#print axioms PC000657.Edge.trialSingle
