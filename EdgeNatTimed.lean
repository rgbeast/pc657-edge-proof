module
public import EdgeNatCube
public import EdgeStageLink
@[expose] public section
namespace PC000657.Edge.NatCube
open Cut NatScore NatScore.Diff

def timedBill (f : Count) (d h l : ℕ) (U : Timed.Rates) (Z : ℕ) (a : Color) :=
  let v000 := f a a a a a a
  let v100 := f 0 0 a a a a
  let v010 := f a a 0 0 a a
  let v001 := f a a a a 0 0
  let v110 := f 0 0 0 0 a a
  let v101 := f 0 0 a a 0 0
  let v011 := f a a 0 0 0 0
  let v111 := f 0 0 0 0 0 0
  let firstLast :=
    ((((pay (U 0 0) Z d (f a 0 a a a a) v000 v100).plus
       (pay (U 1 0) Z h (f a a a 0 a a) v000 v010)).plus
       (pay (U 2 0) Z l (f a a a a a 0) v000 v001)).plus
       (pay (U 0 2) Z d (f a 0 0 0 0 0) v011 v111)).plus
       (pay (U 1 2) Z h (f 0 0 a 0 0 0) v101 v111)
  let middle :=
    ((((pay (U 0 1) Z d (f a 0 0 0 a a) v010 v110).plus
       (pay (U 0 1) Z d (f a 0 a a 0 0) v001 v101)).plus
       (pay (U 1 1) Z h (f 0 0 a 0 a a) v100 v110)).plus
       (pay (U 1 1) Z h (f a a a 0 0 0) v001 v011)).plus
       (pay (U 2 1) Z l (f 0 0 a a a 0) v100 v101)
  plus (scale 2 (firstLast.plus (pay (U 2 2) Z l (f 0 0 0 0 a 0) v110 v111)))
    (middle.plus (pay (U 2 1) Z l (f a a 0 0 a 0) v010 v011))

theorem timedBill_val {c : CaseKey} (T : Table c) (U : Timed.Rates) (Z : ℕ) (a : Color) :
    (timedBill (join (c := c) T) c.d c.h c.l U Z a).val =
      Cube.edges (Timed.atStep U (fun u => price3 (c := c) T u Z a)) := by
  simp only [timedBill,plus_val,scale_val,pay_val,Nat.cast_ofNat]
  rfl

end PC000657.Edge.NatCube
#print axioms PC000657.Edge.NatCube.timedBill_val
