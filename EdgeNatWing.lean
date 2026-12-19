module
public import EdgeNatBound
public import EdgeWingPrune
@[expose] public section
namespace PC000657.Edge.Wing
open Pool
open Private (M)

def directLabel (x : ℕ) (a : M) :=
  unpack x 0 + 16*unpack x 1 + (if a.val.testBit 0 then 256 else 0) +
    (if a.val.testBit 1 then 512 else 0)

def directCode (z : ℕ) (b : M) (x : ℕ) (a : M) (y : ℕ) (i : Fin 5) :=
  2 * unpack x i + Private.bit a i +
    32 * (2 * unpack y i + 32 * (2 * unpack z i + Private.bit b i))

theorem directLabel_eq (x : ℕ) (a : M) : directLabel x a = label (unpack x) a := by
  simp [directLabel,label,colors,missing]

theorem directCode_eq (z : ℕ) (b : M) (x : ℕ) (a : M) (y : ℕ) :
    directCode z b x a y = code z b x a y := by
  funext i
  simp [directCode,code,pairCode,digit,Private.bit,colors,missing]

def natCore (h U : ℕ) (bs : List Panel) (z : ℕ) (b : M) (y x : ℕ) (a : M) :=
  !(decide (directLabel x a ≤ directLabel z b) && Private.sorted (directCode z b x a y)) ||
    bs.all (NatScore.good (Cut.stats (c := K h) (table h x y z a b) U))

theorem natCore_sound {h U : ℕ} {bs : List Panel} {z : ℕ} {b : M} {y x : ℕ}
    (ok : Private.triples.all (natCore h U bs z b y x) = true) :
    Private.triples.all (core h U bs z b y x) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have e := List.all_eq_true.mp ok a ha
  rw [natCore,directLabel_eq,directLabel_eq,directCode_eq,Bool.or_eq_true] at e
  rw [core,Bool.or_eq_true]
  exact e.imp_right fun pass => List.all_eq_true.mpr fun p hp =>
    NatScore.good_sound _ p (List.all_eq_true.mp pass p hp)

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.natCore_sound
