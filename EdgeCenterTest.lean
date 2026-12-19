module
public import EdgeStageLink
public import EdgeSharedTest
@[expose] public section
namespace PC000657.Edge.Center
open Private (M bit sorted)
abbrev D : CaseKey := ⟨3,0,0,0,2,3,3⟩
def table (l t r a b : M) : Cut.Table D where
  weight := ![bit l,fun i => 2 - bit t i,bit r]
  diag := ![a,0,b]

def test (U : Timed.Rates) (bs : List Panel) (l t r a b : M) :=
  !sorted (Shared.column l t r a b) || bs.all (Timed.stats D (table l t r a b) U).good

def check (U : Timed.Rates) (bs : List Panel) := Private.triples.all fun l =>
  Private.pairs.all fun t => Private.triples.all fun r =>
    Private.triples.all fun a => Private.triples.all (test U bs l t r a)

end PC000657.Edge.Center
