module
public import EdgeShared7
public import EdgeShared11
public import EdgeShared13
public import EdgeShared14
public import EdgeShared19
public import EdgeShared21
public import EdgeShared22
public import EdgeShared25
public import EdgeShared26
public import EdgeShared28
@[expose] public section
namespace PC000657.Edge.Shared.Run
open Private (triples M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem complete : Private.triples.all (fun l => fours.all fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun l => fours.all fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)) = true
  simp only [List.all_cons,List.all_nil,slab7,slab11,slab13,slab14,slab19,slab21,slab22,slab25,slab26,slab28,Bool.true_and]
theorem verified : check U bs = true := complete
end PC000657.Edge.Shared.Run
#print axioms PC000657.Edge.Shared.Run.verified
