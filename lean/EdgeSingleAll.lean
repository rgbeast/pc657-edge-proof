module
public import EdgeSingle15
public import EdgeSingle23
public import EdgeSingle27
public import EdgeSingle29
public import EdgeSingle30
@[expose] public section
namespace PC000657.Edge.OneDiag.Run
open Private (M)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem complete : Shared.fours.all (fun l => Private.triples.all fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs l t r a)) = true := by
  change ([15,23,27,29,30] : List M).all (fun l => Private.triples.all fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs l t r a)) = true
  simp only [List.all_cons,List.all_nil,slab15,slab23,slab27,slab29,slab30,Bool.true_and]
theorem verified : check U bs = true := complete
end PC000657.Edge.OneDiag.Run
#print axioms PC000657.Edge.OneDiag.Run.verified
