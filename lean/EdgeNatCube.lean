module
public import EdgeNatBound
public import EdgeCut
@[expose] public section
namespace PC000657.Edge.NatCube
open Cut NatScore NatScore.Diff
abbrev Count := Color → Color → Color → Color → Color → Color → ℕ

def pay (U Z d C A B : ℕ) : Diff :=
  ⟨d * (50000*Z + 5*U^2 * max A B),d * (U * Nat.sqrt (1000000*C*Z))⟩

theorem pay_val (U Z d C A B : ℕ) :
    (pay U Z d C A B).val = d * Pair.numerator U Z C A B := by
  simp only [pay,val,Pair.numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (1000:ℕ)^2 = 1000000 by decide]
  ring

-- Each vertex is named once. A one in its subscript denotes a completed switch.
def bill (f : Count) (d h l U Z : ℕ) (a : Color) :=
  let v000 := f a a a a a a
  let v100 := f 0 0 a a a a
  let v010 := f a a 0 0 a a
  let v001 := f a a a a 0 0
  let v110 := f 0 0 0 0 a a
  let v101 := f 0 0 a a 0 0
  let v011 := f a a 0 0 0 0
  let v111 := f 0 0 0 0 0 0
  let p := pay U Z
  let firstLast :=
    ((((p d (f a 0 a a a a) v000 v100).plus
       (p h (f a a a 0 a a) v000 v010)).plus
       (p l (f a a a a a 0) v000 v001)).plus
       (p d (f a 0 0 0 0 0) v011 v111)).plus
       (p h (f 0 0 a 0 0 0) v101 v111)
  let middle :=
    ((((p d (f a 0 0 0 a a) v010 v110).plus
       (p d (f a 0 a a 0 0) v001 v101)).plus
       (p h (f 0 0 a 0 a a) v100 v110)).plus
       (p h (f a a a 0 0 0) v001 v011)).plus
       (p l (f 0 0 a a a 0) v100 v101)
  plus (scale 2 (firstLast.plus (p l (f 0 0 0 0 a 0) v110 v111)))
    (middle.plus (p l (f a a 0 0 a 0) v010 v011))

theorem bill_val {c : CaseKey} (T : Table c) (U Z : ℕ) (a : Color) :
    (bill (join (c := c) T) c.d c.h c.l U Z a).val =
      Cube.edges (price3 (c := c) T U Z a) := by
  simp only [bill,plus_val,scale_val,pay_val,Nat.cast_ofNat]
  rfl

theorem pos_round (x : Diff) : up x.pos 300 = (ceilDiv x.val 300).toNat := by
  apply le_antisymm
  · have e := (ceilDiv_le x.val 300 (ceilDiv x.val 300) (by decide)).mp le_rfl
    apply Nat.le_of_lt_succ
    unfold up
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 300)]
    unfold pos val at *
    omega
  · rw [Int.toNat_le]
    exact round_bound x.val x.pos 300 (by decide) (pos_val x)

end PC000657.Edge.NatCube
#print axioms PC000657.Edge.NatCube.bill_val
#print axioms PC000657.Edge.NatCube.pos_round
