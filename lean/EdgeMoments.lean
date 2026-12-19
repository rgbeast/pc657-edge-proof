module
public import EdgePairFast
@[expose] public section
namespace PC000657.Edge
open Finset

-- The panel parameter N varies, while the centered coordinates do not.
theorem quadratic_sum {J : Type} [Fintype J] (x y : J → ℤ) (n : ℤ) :
    (∑ a, (n*x a + y a)^2) =
    n^2 * (∑ a, x a ^ 2) + 2*n * (∑ a, x a*y a) + ∑ a, y a ^ 2 := by
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

structure Moments where
  w : ℕ
  Z : ℕ
  A : ℤ
  B : ℤ
  C : ℤ
  P : ℤ
  S : ℤ
  XX : ℤ
  XY : ℤ
  YY : ℤ

namespace Moments

def collect {J : Type} [Fintype J] (Z : ℕ) (A B C : ℤ) (X Y : J → ℤ) : Moments :=
  let w := Fintype.card J
  let P := ∑ a, X a
  let S := ∑ a, Y a
  let x := fun a => w * X a - P
  let y := fun a => w * Y a - S
  ⟨w,Z,A,B,C,P,S,∑ a, x a ^ 2,∑ a, x a*y a,∑ a, y a ^ 2⟩

def score (s : Moments) (b : Panel) (r : ℤ) :=
  let w := (s.w : ℤ)
  let Z := (s.Z : ℤ)
  let R := (b.hi : ℤ)
  let H := 1000*s.A-r*Z-(1000-r)*s.B
  let W := (1000-r)*w*1000000*Z+s.C*w*1000000-R*(2000-r)*s.S+
    b.T*H*1000*w+(b.M*s.B-b.V*Z)*w*1000000
  let G := (1000-r)*(R*s.S-w*1000000*Z)+b.V*s.B*w*1000000+b.B*H*w*1000
  let D := b.N^2*s.XX+2*b.N*s.XY+s.YY
  G + ceilDiv (W^2) (4*b.M*w*1000000*Z) + ceilDiv (R*1000*D) (4*b.N*w*Z)

theorem score_eq {J : Type} [Fintype J] (Z : ℕ) (A B C : ℤ) (X Y : J → ℤ)
    (b : Panel) (r : ℤ) :
    (collect Z A B C X Y).score b r =
    intScore (Fintype.card J) 1000 Z A B (∑ a, X a) (∑ a, Y a) C
      b.M b.V b.T b.B b.N b.hi r X Y := by
  let w : ℤ := Fintype.card J
  have d := quadratic_sum (fun a => w * X a - ∑ i, X i) (fun a => w * Y a - ∑ i, Y i) b.N
  simp only [← add_sub_assoc] at d
  dsimp only [score,collect,intScore]
  rw [← d]
  rfl

def good (s : Moments) (b : Panel) :=
  let limit := -((s.w : ℤ)*1000000000*s.Z)
  decide (0 < s.w ∧ 0 < s.Z ∧ 0 < b.M ∧ 0 < b.N ∧
    125 * s.score b b.lo ≤ limit ∧ 125 * s.score b b.hi ≤ limit)

def ofRow (c : CaseKey) (mass : Weights) (Z : ℕ) (cost : Fin 5 → ℤ) :=
  collect Z (mass 0) (mass 1) (cost 1)
    (fun a : Rest c => mass a.val) (fun a => cost a.val)

theorem good_eq (c : CaseKey) (mass : Weights) (Z : ℕ) (cost : Fin 5 → ℤ) :
    (ofRow c mass Z cost).good = Pair.scoreRow c mass Z cost := by
  funext b
  apply Bool.eq_iff_iff.mpr
  unfold good Pair.scoreRow ofRow
  rw [decide_eq_true_eq,decide_eq_true_eq,score_eq,score_eq]
  rfl

def free (m d h U : ℕ) (x y : Weights) :=
  let mass := Pair.directMass m x y
  let Z := ∑ a, mass a
  let cost := fun a : Fin 5 => if a ∉ missing m then
    ((ceilDiv (Pair.fast d h x y U Z a) 100).toNat : ℤ) else 0
  ofRow (Pair.key m d h) mass Z cost

theorem free_eq (m d h U : ℕ) (x y : Weights) :
    (free m d h U x y).good = Pair.direct m d h U x y := by
  dsimp only [free,Pair.direct]
  rw [good_eq]

end Moments
end PC000657.Edge
#print axioms PC000657.Edge.Moments.good_eq
#print axioms PC000657.Edge.Moments.free_eq
