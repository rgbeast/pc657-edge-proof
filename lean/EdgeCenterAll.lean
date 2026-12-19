module
public import EdgeCenter7
public import EdgeCenter11
public import EdgeCenter13
public import EdgeCenter14
public import EdgeCenter19
public import EdgeCenter21
public import EdgeCenter22
public import EdgeCenter25
public import EdgeCenter26
public import EdgeCenter28
@[expose] public section
namespace PC000657.Edge.Center.Run
open Private (triples M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem complete : Private.triples.all (fun l => Private.pairs.all fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun l => Private.pairs.all fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)) = true
  simp only [List.all_cons,List.all_nil,slab7,slab11,slab13,slab14,slab19,slab21,slab22,slab25,slab26,slab28,Bool.true_and]
theorem verified : check U bs = true := complete
end PC000657.Edge.Center.Run
#print axioms PC000657.Edge.Center.Run.verified
