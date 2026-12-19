module
public import EdgeCoupling
@[expose] public section

namespace PC000657.Edge
open Finset
variable {Y J : Type} [Fintype Y] [Fintype J]

/-- A chain of comparisons can be used even when intermediate laws arise
from incompatible exterior vertices. Only the endpoint laws are retained. -/
theorem path (n : ℕ) (P : ℕ → Y → ℝ) (b : ℕ → ℝ)
    (step : ∀ i < n, dist (P i) (P (i+1)) ≤ b i) :
    dist (P 0) (P n) ≤ ∑ i ∈ range n, b i := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [sum_range_succ]
    exact (triangle _ (P n) _).trans (add_le_add
      (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) (step n (by omega)))

/-- With at most D remaining variation per differing color pair, a child
comparison costs at most D times the missing common mass. -/
theorem child (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : 0 ≤ b) (hab : b ≤ a)
    (hp : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1-a-b)
    (D : ℝ) (first : dist g f ≤ D) (rest : ∀ j, dist (k j) f ≤ D) :
    dist (fun y => (b*g y+∑ j, p j*k j y)/(1-a))
      (fun y => (a*f y+∑ j, p j*k j y)/(1-b)) ≤
      (1-(∑ j, p j)/max (1-a) (1-b))*D := by
  refine (comparison _ _ _ f g k ha hb hab hp mass).trans ?_
  rw [← switchCost a b _ ha hab mass, div_mul_eq_mul_div _ _ D, add_mul, mul_assoc, sum_mul]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr ha).le
  exact add_le_add (mul_le_mul_of_nonneg_left first hb)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (rest j) (hp j))
      (div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr (hab.trans_lt ha)).le))

theorem averagePaths {O : Type} [Fintype O] (ν : Mix O)
    (n : ℕ) (f g : Y → ℝ) (P : O → ℕ → Y → ℝ) (w : O → ℕ → ℝ) (K : ℝ)
    (start : ∀ o, P o 0 = f) (stop : ∀ o, P o n = g)
    (step : ∀ o i, i < n → dist (P o i) (P o (i+1)) ≤ w o i*K) :
    dist f g ≤ (∑ o, ∑ i ∈ range n, ν.w o * w o i)*K := by
  have bound (o : O) : dist f g ≤ ∑ i ∈ range n, w o i*K := by
    simpa only [start, stop] using path n (P o) (fun i => w o i*K) (step o)
  have h := ν.mono bound
  rw [Mix.const] at h
  simpa only [Mix.E, sum_mul, mul_sum, mul_assoc] using h
end PC000657.Edge
#print axioms PC000657.Edge.child
#print axioms PC000657.Edge.averagePaths
