module
public import EdgeScale
@[expose] public section

namespace PC000657.Edge
open Finset
noncomputable section
variable {J Y : Type} [Fintype J] [Fintype Y]

def dist (p q : Y → ℝ) := (1/2 : ℝ) * ∑ y, |p y - q y|

theorem triangle (p q r : Y → ℝ) : dist p r ≤ dist p q + dist q r := by
  unfold dist
  rw [← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => abs_sub_le _ _ _) (by norm_num)

omit [Fintype Y] in
/-- Transport the excess to the color forbidden on the first side.
The functions indexed by colors may be joint distributions on any observation. -/
theorem split (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : b < 1) (mass : ∑ j, p j = 1-a-b)
    (y : Y) :
    (b*g y+∑ j, p j*k j y)/(1-a) - (a*f y+∑ j, p j*k j y)/(1-b) =
    (b*(g y-f y)+(a-b)/(1-b)*∑ j, p j*(k j y-f y))/(1-a) := by
  simp only [mul_sub (p _) (k _ y) (f y), sum_sub_distrib, ← sum_mul, mass]
  have h : 0 < 1-a := sub_pos.mpr ha
  have h' : 0 < 1-b := sub_pos.mpr hb
  field_simp
  ring

theorem comparison (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : 0 ≤ b) (hab : b ≤ a)
    (hp : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1-a-b) :
    dist (fun y => (b*g y+∑ j, p j*k j y)/(1-a))
      (fun y => (a*f y+∑ j, p j*k j y)/(1-b)) ≤
    (b*dist g f + (a-b)/(1-b)*∑ j, p j*dist (k j) f)/(1-a) := by
  have a' := sub_pos.mpr ha
  have b' := sub_pos.mpr (hab.trans_lt ha)
  have rat := div_nonneg (sub_nonneg.mpr hab) b'.le
  have point (y : Y) :
      |(b*g y+∑ j, p j*k j y)/(1-a) - (a*f y+∑ j, p j*k j y)/(1-b)| ≤
      (b*|g y-f y|+(a-b)/(1-b)*∑ j, p j*|k j y-f y|)/(1-a) := by
    rw [split a b p f g k ha (hab.trans_lt ha) mass, abs_div, abs_of_pos a']
    apply div_le_div_of_nonneg_right _ a'.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg rat]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ rat)
    simpa only [abs_mul, abs_of_nonneg (hp _)] using
      (abs_sum_le_sum_abs (fun j => p j*(k j y-f y)) univ)
  unfold dist
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => point y) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  simp only [← mul_sum, mul_left_comm _ (1/2 : ℝ)]
  apply le_of_eq
  ring

/-- Common colors have identical unnormalized counts. The maximal coupling
cost of a switch is the missing mass under the larger denominator. -/
theorem switchCost (a b s : ℝ) (ha : a < 1) (hab : b ≤ a) (mass : s = 1-a-b) :
    (b + (a-b)/(1-b)*s)/(1-a) = 1-s/max (1-a) (1-b) := by
  rw [max_eq_right (by linarith), mass]
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr (hab.trans_lt ha)
  field_simp
  ring

end
end PC000657.Edge
#print axioms PC000657.Edge.comparison
#print axioms PC000657.Edge.switchCost
