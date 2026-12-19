module
public import EdgeMoments
@[expose] public section
namespace PC000657.Edge.NatScore

-- Store a signed expression as a difference without normalizing partial sums.
structure Diff where
  p : ℕ
  n : ℕ

namespace Diff
def val (x : Diff) : ℤ := (x.p : ℤ) - x.n
def nat (x : ℕ) : Diff := ⟨x,0⟩
def int (x : ℤ) : Diff := ⟨x.toNat,(-x).toNat⟩
def plus (x y : Diff) : Diff := ⟨x.p+y.p,x.n+y.n⟩
def minus (x y : Diff) : Diff := ⟨x.p+y.n,x.n+y.p⟩
def scale (k : ℕ) (x : Diff) : Diff := ⟨k*x.p,k*x.n⟩
def times (x y : Diff) : Diff := ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩
def square (x : Diff) := (x.p-x.n+(x.n-x.p))^2
def pos (x : Diff) := x.p-x.n
@[simp] theorem nat_val (x : ℕ) : (nat x).val = x := by simp [val,nat]
@[simp] theorem int_val (x : ℤ) : (int x).val = x := by simp only [val,int]; omega
@[simp] theorem plus_val (x y : Diff) : (plus x y).val = x.val + y.val := by
  simp [val,plus]; ring
@[simp] theorem minus_val (x y : Diff) : (minus x y).val = x.val - y.val := by
  simp [val,minus]; ring
@[simp] theorem scale_val (k : ℕ) (x : Diff) : (scale k x).val = k*x.val := by
  simp [val,scale,mul_sub]
@[simp] theorem times_val (x y : Diff) : (times x y).val = x.val*y.val := by
  simp [val,times]; ring
@[simp] theorem square_val (x : Diff) : (x.square : ℤ) = x.val^2 := by
  unfold square
  rw [Nat.cast_pow]
  by_cases h : x.n ≤ x.p
  · congr 1; unfold val; omega
  rw [show ((x.p - x.n + (x.n - x.p) : ℕ) : ℤ) = -x.val by unfold val; omega,neg_sq]
theorem pos_val (x : Diff) : x.val ≤ (x.pos : ℤ) := by unfold val pos; omega
end Diff

open Diff

def H (s : Moments) (r : ℕ) :=
  minus (minus (scale 1000 (int s.A)) (nat (r*s.Z))) (scale (1000-r) (int s.B))

def W (s : Moments) (b : Panel) (r : ℕ) :=
  plus (plus (minus (plus (nat ((1000-r)*s.w*1000000*s.Z))
    (scale (s.w*1000000) (int s.C))) (scale (b.hi*(2000-r)) (int s.S)))
    (scale (1000*s.w) (times (int b.T) (H s r))))
    (scale (s.w*1000000) (minus (scale b.M (int s.B)) (scale s.Z (int b.V))))

def G (s : Moments) (b : Panel) (r : ℕ) :=
  plus (plus (scale (1000-r) (minus (scale b.hi (int s.S)) (nat (s.w*1000000*s.Z))))
    (scale (s.w*1000000) (times (int b.V) (int s.B))))
    (scale (s.w*1000) (times (int b.B) (H s r)))

def D (s : Moments) (b : Panel) :=
  plus (plus (scale (b.N^2) (int s.XX)) (scale (2*b.N) (int s.XY))) (int s.YY)

def up (a b : ℕ) := (a+b-1)/b

def test (s : Moments) (b : Panel) (r : ℕ) :=
  let g := G s b r
  let u := up (W s b r).square (4*b.M*s.w*1000000*s.Z)
  let v := up (b.hi*1000*(D s b).pos) (4*b.N*s.w*s.Z)
  decide (125*(g.p+u+v)+s.w*1000000000*s.Z ≤ 125*g.n)

def good (s : Moments) (b : Panel) :=
  decide (0 < s.w ∧ 0 < s.Z ∧ 0 < b.M ∧ 0 < b.N ∧ b.lo ≤ 1000 ∧ b.hi ≤ 1000) &&
    test s b b.lo && test s b b.hi
end PC000657.Edge.NatScore
