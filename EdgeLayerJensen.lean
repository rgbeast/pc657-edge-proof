module
public import EdgeInterval
@[expose] public section
namespace PC000657.Edge.Mix
open Finset
noncomputable section
variable {Ω J : Type} [Fintype Ω] [Fintype J] (μ : Mix Ω)

theorem upper_convex (q x y : Ω → ℝ) (u : ℝ) (hu : 0 ≤ u) (hq : ∀ i, 0 ≤ q i) :
    1 - 2*u*Real.sqrt (μ.E q) + u^2 * max (μ.E x) (μ.E y) ≤
      μ.E (fun i => 1 - 2*u*Real.sqrt (q i) + u^2 * max (x i) (y i)) := by
  have hs : μ.E (fun i => Real.sqrt (q i)) ≤ Real.sqrt (μ.E q) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [Real.sq_sqrt (hq _)] using μ.square (fun i => Real.sqrt (q i))
  have mm : max (μ.E x) (μ.E y) ≤ μ.E (fun i => max (x i) (y i)) :=
    max_le (μ.mono fun _ => le_max_left _ _) (μ.mono fun _ => le_max_right _ _)
  rw [add, sub, const, scale, scale]
  exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (by positivity)) _)
    (mul_le_mul_of_nonneg_left mm (sq_nonneg _))

theorem pen_convex (x y : Ω → ℝ) (m v : ℝ) (hm : 0 < m) :
    pen m v (μ.E x) (μ.E y) ≤ μ.E (fun i => pen m v (x i) (y i)) := by
  have e := μ.square (fun i => m*x i + y i - v)
  rw [sub,add,scale,const] at e
  unfold pen
  rw [scale]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem dual_convex (m v t l n R : ℝ) (hm : 0 < m) (hn : 0 < n) (hR : 0 ≤ R)
    (g b z h : Ω → ℝ) (P D : J → Ω → ℝ) :
    dual m v t l n R (μ.E g) (μ.E b) (μ.E z) (μ.E h) (fun j => μ.E (P j)) (fun j => μ.E (D j)) ≤
      μ.E (fun i => dual m v t l n R (g i) (b i) (z i) (h i)
        (fun j => P j i) (fun j => D j i)) := by
  have main := μ.pen_convex b (fun i => z i + t*h i) m v hm
  rw [add,scale] at main
  unfold dual
  rw [add,add,add,add,scale,scale,scale,swap (f := fun j i => pen n 0 (P j i) (D j i))]
  exact add_le_add (add_le_add le_rfl main) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => μ.pen_convex (P j) (D j) n 0 hn) hR)

theorem score_convex (m v t l n R : ℝ) (hm : 0 < m) (hn : 0 < n) (hR : 0 ≤ R)
    (a b c d : Ω → ℝ) (P D : J → Ω → ℝ) (r : ℝ) :
    score m v t l n R (μ.E a) (μ.E b) (μ.E c) (μ.E d) (fun j => μ.E (P j)) (fun j => μ.E (D j)) r ≤
    μ.E (fun i => score m v t l n R (a i) (b i) (c i) (d i) (fun j => P j i) (fun j => D j i) r) := by
  have e := μ.dual_convex m v t l n R hm hn hR (fun i => (1-r)*(R*d i-1)) b
    (fun i => 1-r+c i-R*(2-r)*d i) (fun i => a i-r-(1-r)*b i) P D
  rw [scale,sub,scale,const,sub,add,const,scale,sub,sub,const,scale] at e
  exact e

end
end PC000657.Edge.Mix
#print axioms PC000657.Edge.Mix.upper_convex
#print axioms PC000657.Edge.Mix.score_convex
