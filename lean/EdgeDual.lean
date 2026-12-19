module
public import Solution
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

namespace PC000657.Edge
open Finset
noncomputable section

variable {Ω J : Type} [Fintype Ω] [Fintype J]

structure Mix (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

namespace Mix
variable (μ : Mix Ω)
def E (f : Ω → ℝ) := ∑ i, μ.w i * f i

theorem mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : μ.E f ≤ μ.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem const (x : ℝ) : μ.E (fun _ => x) = x := by
  simp only [E, ← sum_mul, μ.norm, one_mul]

theorem add (f g : Ω → ℝ) : μ.E (fun i => f i + g i) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) : μ.E (fun i => f i - g i) = μ.E f - μ.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (x : ℝ) (f : Ω → ℝ) : μ.E (fun i => x * f i) = x * μ.E f := by
  simp only [E, mul_sum, mul_left_comm x]

theorem swap (f : J → Ω → ℝ) : μ.E (fun i => ∑ j, f j i) = ∑ j, μ.E (f j) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem square (f : Ω → ℝ) : μ.E f ^ 2 ≤ μ.E (fun i => f i ^ 2) := by
  have h := μ.mono (f := fun i => (2*μ.E f)*f i - μ.E f ^ 2)
    (g := fun i => f i ^ 2) fun i => by nlinarith [sq_nonneg (μ.E f - f i)]
  rw [sub, scale, const] at h
  linarith

/-- The normalized common count and both denominators use one mixing law. -/
theorem envelope (q x y : Ω → ℝ) (u : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hM : 0 < max (μ.E x) (μ.E y)) :
    1 - μ.E q / max (μ.E x) (μ.E y) ≤
      μ.E (fun i => 1 - 2*u*Real.sqrt (q i) + u^2*max (x i) (y i)) := by
  let M := max (μ.E x) (μ.E y)
  let s := μ.E (fun i => Real.sqrt (q i))
  have h : s^2 ≤ μ.E q := by
    simpa only [Real.sq_sqrt (hq _)] using μ.square (fun i => Real.sqrt (q i))
  have h' : 2*u*s - u^2*M ≤ μ.E q / M := by
    rw [le_div_iff₀ hM]
    linarith only [h, sq_nonneg (s-u*M)]
  have mm : M ≤ μ.E (fun i => max (x i) (y i)) :=
    max_le (μ.mono fun i => le_max_left _ _) (μ.mono fun i => le_max_right _ _)
  rw [add, sub, const, scale, scale]
  unfold s M at *
  linarith only [h', mul_le_mul_of_nonneg_left mm (sq_nonneg u)]

def pen (m v x y : ℝ) := (4*m)⁻¹ * (m*x+y-v)^2

theorem product (x y : Ω → ℝ) (m v : ℝ) (hm : 0 < m) :
    μ.E x * μ.E y ≤ v * μ.E x + μ.E (fun i => pen m v (x i) (y i)) := by
  have h := μ.square (fun i => m*x i + y i - v)
  rw [sub, add, scale, const] at h
  unfold pen
  rw [scale, ← sub_le_iff_le_add', le_inv_mul_iff₀ (by positivity : (0:ℝ)<4*m)]
  linarith only [h, sq_nonneg (m*μ.E x-μ.E y+v)]

def dual (m v t l n R : ℝ) (g b z h : ℝ) (P D : J → ℝ) :=
  g + v*b + l*h + pen m v b (z+t*h) + R * ∑ j, pen n 0 (P j) (D j)

/-- A certificate on pure rows bounds products of averages for any distribution.
Only the mixture must satisfy the linear equality. -/
theorem mixture (m v t l n R : ℝ) (hm : 0 < m) (hn : 0 < n) (hR : 0 ≤ R)
    (g b z h : Ω → ℝ) (P D : J → Ω → ℝ) (zero : μ.E h = 0)
    (rows : ∀ i, dual m v t l n R (g i) (b i) (z i) (h i)
      (fun j => P j i) (fun j => D j i) ≤ -1/125) :
    μ.E g + μ.E b * μ.E z + R * ∑ j, μ.E (P j) * μ.E (D j) ≤ -1/125 := by
  have main := μ.product b (fun i => z i + t*h i) m v hm
  rw [add, scale, zero, mul_zero, add_zero] at main
  have rest := sum_le_sum (s := univ) fun j _ => μ.product (P j) (D j) n 0 hn
  simp only [zero_mul, zero_add] at rest
  have upper := μ.mono rows
  unfold dual at upper
  rw [add, add, add, add, scale, scale, zero, mul_zero, add_zero,
    scale, swap (f := fun j i => pen n 0 (P j i) (D j i)), const] at upper
  linarith only [main, mul_le_mul_of_nonneg_left rest hR, upper]

theorem centered (p C : J → ℝ) (s d : ℝ) (mean : ∑ j, (C j - d) = 0) :
    ∑ j, p j * C j = (∑ j, p j)*d + ∑ j, (p j-s)*(C j-d) := by
  have eq (j : J) : p j * C j = p j*d + (p j-s)*(C j-d) + s*(C j-d) := by ring
  simp only [eq, sum_add_distrib, ← sum_mul, ← mul_sum, mean, mul_zero, add_zero]

/-- The finite test implies the two-step contraction, given the row coordinates
and the common mixing law. The color index J excludes both changed colors. -/
theorem contraction (m v t l n r R : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (a b c s d : Ω → ℝ) (p C : J → Ω → ℝ)
    (ha : 0 ≤ μ.E a) (ha' : μ.E a < 1)
    (ratio : μ.E a = r + (1-r)*μ.E b)
    (mass : ∑ j, μ.E (p j) = 1 - μ.E a - μ.E b)
    (mean : ∑ j, (μ.E (C j) - μ.E d) = 0)
    (pos : 0 ≤ ∑ j, μ.E (p j) * μ.E (C j))
    (rows : ∀ i, dual m v t l n R ((1-r)*(R*d i-1)) (b i)
      (1-r+c i-R*(2-r)*d i) (a i-r-(1-r)*b i)
      (fun j => p j i-s i) (fun j => C j i-d i) ≤ -1/125) :
    (μ.E b * μ.E c + r * ∑ j, μ.E (p j) * μ.E (C j)) / (1-μ.E a) ≤ 124/125 := by
  have zero : μ.E (fun i => a i-r-(1-r)*b i) = 0 := by
    rw [sub, sub, const, scale, ratio]
    ring
  have up := μ.mixture m v t l n R hm hn (hr.trans hrR)
    (fun i => (1-r)*(R*d i-1)) b (fun i => 1-r+c i-R*(2-r)*d i)
    _ (fun j i => p j i-s i) (fun j i => C j i-d i) zero rows
  simp only [sub, add, scale, const] at up
  have center := centered (fun j => μ.E (p j)) (fun j => μ.E (C j)) (μ.E s) (μ.E d) mean
  rw [mass] at center
  have bound : μ.E a - 1 + μ.E b * μ.E c + R * ∑ j, μ.E (p j) * μ.E (C j) ≤ -1/125 := by
    rw [center, ratio]
    linarith only [up]
  rw [div_le_iff₀ (sub_pos.mpr ha')]
  linarith only [ha, bound, mul_le_mul_of_nonneg_right hrR pos]

end Mix
end
end PC000657.Edge
#print axioms PC000657.Edge.Mix.envelope
#print axioms PC000657.Edge.Mix.contraction
