module
public import Solution
@[expose] public section
namespace PC000657.Overlap
open Finset
variable {X : Type} [Fintype X]

/-- A positive probability of matching the entire separator from a transport
bound and bounds on the change of the two masses under repair. -/
theorem transport (p q : X → ℝ) (π cost : X → X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (nonneg : ∀ x y, 0 ≤ π x y)
    (row : ∀ x, ∑ y, π x y = p x) (col : ∀ y, ∑ x, π x y = q y)
    (price : ∀ x y, 0 ≤ cost x y)
    (rp : ∀ x y, p x ≤ Real.exp (cost x y) * p y)
    (rq : ∀ x y, q y ≤ Real.exp (cost x y) * q x)
    (m : ℝ) (budget : ∑ x, ∑ y, π x y * cost x y ≤ m) :
    (1/2 : ℝ) * ∑ x, |p x - q x| ≤ 1 - Real.exp (-m)/2 := by
  let a x := min (p x) (q x) / p x
  let b x := min (p x) (q x) / q x
  have pa x : 0 ≤ a x := div_nonneg (le_min (hp x).le (hq x).le) (hp x).le
  have pb x : 0 ≤ b x := div_nonneg (le_min (hp x).le (hq x).le) (hq x).le
  have point (x y) : Real.exp (-cost x y) ≤ a x + b y := by
    have small : Real.exp (-cost x y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (price x y))
    rcases le_total (p y) (q x) with h|h
    · refine le_trans ?_ (le_add_of_nonneg_right (pb y))
      refine (le_div_iff₀ (hp x)).mpr (le_min (mul_le_of_le_one_left (hp x).le small) ?_)
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (rp x y).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    · refine le_trans ?_ (le_add_of_nonneg_left (pa x))
      refine (le_div_iff₀ (hq y)).mpr (le_min ?_ (mul_le_of_le_one_left (hq y).le small))
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (rq x y).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  have norm : ∑ x, ∑ y, π x y = 1 := by simp only [row,pn]
  have bound (x y) :
      π x y * (1+m) * Real.exp (-m) - π x y * cost x y * Real.exp (-m) ≤
        π x y * a x + π x y * b y := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m-cost x y)) (Real.exp_pos (-m)).le
    rw [← Real.exp_add, show m - cost x y + -m = -cost x y by ring] at e
    linarith only [mul_le_mul_of_nonneg_left (e.trans (point x y)) (nonneg x y)]
  have la : ∑ x, ∑ y, π x y * a x = ∑ x, min (p x) (q x) := by
    simp only [← sum_mul, row, a, mul_div_cancel₀ _ (hp _).ne']
  have lb : ∑ x, ∑ y, π x y * b y = ∑ x, min (p x) (q x) := by
    rw [sum_comm]
    simp only [← sum_mul, col, b, mul_div_cancel₀ _ (hq _).ne']
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => bound x y
  simp only [sum_sub_distrib, sum_add_distrib] at h
  rw [la,lb] at h
  simp only [← sum_mul,norm] at h
  have abs (x) : |p x-q x| = p x + q x - 2*min (p x) (q x) := by
    rcases le_total (p x) (q x) with e|e
    · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]; ring
    · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]; ring
  simp only [abs,sum_sub_distrib,sum_add_distrib,← mul_sum,pn,qn]
  linarith only [h,mul_le_mul_of_nonneg_right budget (Real.exp_pos (-m)).le]

end PC000657.Overlap
#print axioms PC000657.Overlap.transport
