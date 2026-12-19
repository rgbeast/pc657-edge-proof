module
public import EdgeDual
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace PC000657.Edge.Mix
open Finset
noncomputable section
variable {J : Type} [Fintype J]

def score (m v t l n R a b c d : ℝ) (P D : J → ℝ) (r : ℝ) :=
  dual m v t l n R ((1-r)*(R*d-1)) b (1-r+c-R*(2-r)*d)
    (a-r-(1-r)*b) P D

private theorem quadratic {x y L R r A B T : ℝ}
    (lo : L ≤ r) (hi : r ≤ R) (ht : 0 ≤ T)
    (left : A+B*L+T*(x+y*L)^2 ≤ -1/125)
    (right : A+B*R+T*(x+y*R)^2 ≤ -1/125) :
    A+B*r+T*(x+y*r)^2 ≤ -1/125 := by
  rcases (lo.trans hi).eq_or_lt with eq|lt
  · rwa [le_antisymm lo (hi.trans eq.ge)] at left
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg y))
      (sub_nonneg.mpr hi)) (sub_nonneg.mpr lo)) (sub_nonneg.mpr lt.le)]

/-- R is kept fixed in the majorant, even when evaluating the left endpoint. -/
theorem endpoints (m v t l n R a b c d : ℝ) (P D : J → ℝ) (L r : ℝ)
    (hm : 0 < m) (lo : L ≤ r) (hi : r ≤ R)
    (left : score m v t l n R a b c d P D L ≤ -1/125)
    (right : score m v t l n R a b c d P D R ≤ -1/125) :
    score m v t l n R a b c d P D r ≤ -1/125 := by
  let A := R*d-1+v*b+l*(a-b)+R*∑ j, pen n 0 (P j) (D j)
  let B := 1-R*d+l*(b-1)
  let x := m*b+1+c-2*R*d+t*(a-b)-v
  let y := -1+R*d+t*(b-1)
  have eq (s : ℝ) : score m v t l n R a b c d P D s =
      A+B*s+(4*m)⁻¹*(x+y*s)^2 := by
    unfold score dual A B x y
    rw [show pen m v b (1-s+c-R*(2-s)*d+t*(a-s-(1-s)*b)) =
      (4*m)⁻¹*(x+y*s)^2 by unfold pen x y; ring]
    unfold x y
    ring
  rw [eq] at left right ⊢
  exact quadratic lo hi (by positivity) left right

/-- A lower integer square root yields an upper bound on the normalized step. -/
theorem roundStep (Z M q U s : ℝ) (hz : 0 < Z) (hu : 0 ≤ U)
    (root : s^2 ≤ 1000^2*q*Z) :
    1 - 2*(U/100)*Real.sqrt (q/Z) + (U/100)^2*(M/Z) ≤
      (50000*Z-U*s+5*U^2*M)/(50000*Z) := by
  have hq : 0 ≤ q := by
    apply nonneg_of_mul_nonneg_left _ hz
    linarith only [root, sq_nonneg s]
  have small : s ≤ 1000 * Real.sqrt (q/Z) * Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    convert root using 1
    field_simp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left small hu]

end
end PC000657.Edge.Mix
#print axioms PC000657.Edge.Mix.endpoints
#print axioms PC000657.Edge.Mix.roundStep
