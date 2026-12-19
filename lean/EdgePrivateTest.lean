module
public import EdgeCut
public import EdgePalScore
@[expose] public section
namespace PC000657.Edge.Private
open Finset Cube Cut
abbrev Key (h l : ℕ) : CaseKey := ⟨3,0,0,0,3,h,l⟩
abbrev M := Fin 32
abbrev W := Fin 3 → Weights
def bit (m : M) (a : Fin 5) := if m.val.testBit a.val then 1 else 0
def column (s a b c : M) (i : Fin 5) :=
  8 * bit s i + 4 * bit a i + 2 * bit b i + bit c i
def sorted (f : Fin 5 → ℕ) := decide (f 3 ≤ f 2 ∧ f 4 ≤ f 3)
def weights (s a b c : M) : W :=
  ![fun i => bit s i * (2-bit a i),bit b,bit c]

def count (w : W) : Counts := fun B =>
  ∏ i, ∑ a, if B i a then w i a else 0

def size (w : W) (a b u v p q : Color) := cut (w 0) a b * (cut (w 1) u v * cut (w 2) p q)

theorem size_eq (w : W) (f g : Fin 3 → Color) :
    count w (fun i x => decide (x ≠ f i ∧ x ≠ g i)) =
    size w (f 0) (g 0) (f 1) (g 1) (f 2) (g 2) := by
  simp only [count,Fin.prod_univ_three,size,cut_eq,decide_eq_true_eq,mul_assoc]

theorem plain_eq (w : W) (f : Fin 3 → Color) :
    count w (fun i x => decide (x ≠ f i)) =
    size w (f 0) (f 0) (f 1) (f 1) (f 2) (f 2) := by
  rw [← size_eq w f f]
  simp

variable (d : CaseKey)
def price3 (w : W) (U Z : ℕ) (a : Color) : Charge :=
  fun i x y z =>
    let l := before a x
    let m := before a y
    let r := before a z
    let n := afterStep a x
    let p := afterStep a y
    let q := afterStep a z
    let A := size w l l m m r r
    let B := size w n n p p q q
    let C := size w l n m p r q
    ((key d).deg i : ℤ) * Pair.numerator U Z C A B

theorem price_eq (w : W) (U Z : ℕ) (a : Color) :
    charge d (count w) U Z a = price3 d w U Z a := by
  funext i x y z
  unfold charge price
  dsimp only
  erw [size_eq,plain_eq,plain_eq]
  rfl

def mass (w : W) (a : Color) :=
  if a ∉ missing d.mask then size w a a a a a a else 0

def stats (w : W) (U : ℕ) :=
  let Z := sum5 (mass d w)
  let cost := fun a : Color => if a ∉ missing d.mask then
    ((ceilDiv (edges (price3 d w U Z a)) 300).toNat : ℤ) else 0
  Moments.ofRow (key d) (mass d w) Z cost

theorem stats_eq (w : W) (U : ℕ) :
    (stats d w U).good = FixedTable.verifyUsing (c := key d) (count w) U := by
  have e (a : Color) : count w (fun _ x => decide (x ≠ a)) = size w a a a a a a :=
    plain_eq w (fun _ => a)
  rw [← Cube.verify_eq]
  simp only [stats,Moments.good_eq,sum5_eq,Cube.verify,price_eq,mass,e]
  rfl

def pairs : List M := [3,5,6,9,10,12,17,18,20,24]
def triples : List M := [7,11,13,14,19,21,22,25,26,28]
theorem pairs_ok : ∀ m : M, m ∈ pairs ↔ (colors m).card = 2 := by decide +kernel
theorem triples_ok : ∀ m : M, m ∈ triples ↔ (colors m).card = 3 := by decide +kernel

def test (U : ℕ) (bs : List Panel) (s a b c : M) :=
  !sorted (column s a b c) || bs.all (stats d (weights s a b c) U).good
def check (U : ℕ) (bs : List Panel) := triples.all fun s =>
  pairs.all fun a => pairs.all fun b => pairs.all (test d U bs s a b)

end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.stats_eq
