module
public import EdgePrivateTest
@[expose] public section
namespace PC000657.Edge.Shared
open Cut Cube
open Private (M bit triples sorted)
abbrev K : CaseKey := ⟨3,0,1,1,2,3,2⟩
def table (l t r a b : M) : Table K where
  weight := ![bit l,bit t,bit r]
  diag := ![a,0,b]

def rekey (c : CaseKey) (T : Table K) : Table c where
  weight := T.weight
  diag := T.diag

def chargeMax (T : Table K) (U Z : ℕ) (x : Color) :=
  let fee (d : CaseKey) := edges (Cut.price3 (c := d) (rekey d T) U Z x)
  max (fee K) (max (fee ⟨3,0,1,1,2,2,3⟩) (fee ⟨3,0,1,1,1,3,3⟩))

def stats (T : Table K) (U : ℕ) :=
  let Z := sum5 (mass (c := K) T)
  let cost := fun a : Color => ((ceilDiv (chargeMax T U Z a) 300).toNat : ℤ)
  Moments.ofRow (key K) (mass (c := K) T) Z cost

def fours : List M := [15,23,27,29,30]
theorem fours_ok : ∀ m : M, m ∈ fours ↔ (colors m).card = 4 := by decide +kernel

def column (l t r a b : M) (i : Fin 5) :=
  16 * bit l i + Private.column t r a b i

def test (U : ℕ) (bs : List Panel) (l t r a b : M) :=
  !sorted (column l t r a b) || bs.all (stats (table l t r a b) U).good

def check (U : ℕ) (bs : List Panel) := Private.triples.all fun l => fours.all fun t =>
  Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)

end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.fours_ok
