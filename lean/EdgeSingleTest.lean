module
public import EdgeSharedTest
@[expose] public section
namespace PC000657.Edge.OneDiag
open Private (M bit sorted)
abbrev D := Private.Key 2 2

def table (l t r a b : M) : Cut.Table D where
  weight := ![fun i => bit l i * (2 - bit b i),bit t,bit r]
  diag := ![a,0,0]

def test (U : ℕ) (bs : List Panel) (l t r a b : M) :=
  !sorted (Shared.column l t r a b) ||
    bs.all (Cut.stats (c := D) (table l t r a b) U).good

def check (U : ℕ) (bs : List Panel) := Shared.fours.all fun l =>
  Private.triples.all fun t => Private.pairs.all fun r =>
    Private.triples.all fun a => Private.pairs.all (test U bs l t r a)

end PC000657.Edge.OneDiag
