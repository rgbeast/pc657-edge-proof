module
public import EdgeWingLayerBound
public import EdgeCubeRows
public import EdgeCubeWing
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Pool
open Private (M bit)

def tag (l a : M) := bit l 0 + 2*bit l 1 + 4*bit a 0 + 8*bit a 1

def column (l r a b : M) (y : ℕ) (i : Fin 5) :=
  bit a i + 2*bit l i + 4*unpack y i + 8*(bit b i + 2*bit r i)

def test (bs : List Panel) (r b : M) (y : ℕ) (l a : M) :=
  !(decide (tag l a ≤ tag r b) && Private.sorted (column l r a b y)) ||
    bs.all (NatScore.good (cubeStats 2 170 (NatCube.count (layer l) (unpack y) (layer r) a b)))

def check (bs : List Panel) :=
  masks.all fun r => Private.triples.all fun b => pool10.values.all fun y =>
    masks.all fun l => Private.triples.all (test bs r b y l)

theorem row_pass {bs : List Panel} (pass : check bs = true)
    {r b l a : M} {y : ℕ} (hr : r ∈ masks) (hb : b ∈ Private.triples)
    (hy : y ∈ pool10.values) (hl : l ∈ masks) (ha : a ∈ Private.triples)
    (o : tag l a ≤ tag r b) (s : Private.sorted (column l r a b y) = true)
    {p : Panel} (hp : p ∈ bs) : (make 2 y l r a b).verify 170 p = true := by
  unfold check at pass
  simp only [List.all_eq_true] at pass
  have t := pass r hr b hb y hy l hl a ha
  rw [test,decide_eq_true o,s,Bool.true_and,Bool.not_true,Bool.false_or] at t
  have e := NatScore.good_sound _ p (List.all_eq_true.mp t p hp)
  have eq : NatCube.count (layer l) (unpack y) (layer r) a b =
      Cut.join (c := K 2) (make 2 y l r a b) :=
    NatCube.count_eq (c := K 2) (make 2 y l r a b) ha (.inr hb)
  rw [eq,cubeStats_eq,Cut.stats_eq (c := K 2)] at e
  exact e

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.row_pass
