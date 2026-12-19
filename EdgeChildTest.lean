module
public import EdgePrivateTest
@[expose] public section
namespace PC000657.Edge.Private.Child
open Finset Cube Cut
variable (d : CaseKey)

def stats (w : W) (U : Fin 3 → ℕ) :=
  let Z := sum5 (mass d w)
  let cost := fun a : Color => if a ∉ missing d.mask then
    ((ceilDiv (edges (fun i => price3 d w (U i) Z a i)) 300).toNat : ℤ) else 0
  Moments.ofRow (key d) (mass d w) Z cost

def test (U : Fin 3 → ℕ) (bs : List Panel) (s a b c : M) :=
  !sorted (column s a b c) || bs.all (stats d (weights s a b c) U).good

def check (U : Fin 3 → ℕ) (bs : List Panel) := triples.all fun s =>
  pairs.all fun a => pairs.all fun b => pairs.all (test d U bs s a b)

end PC000657.Edge.Private.Child
