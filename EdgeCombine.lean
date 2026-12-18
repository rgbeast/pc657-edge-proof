module
public import EdgeCoupling
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {J Y Ω T : Type} [Fintype J] [Fintype Y] [Fintype Ω] [Fintype T]

/-- One bound per step of every order. Each step uses the same probability
measure on pure rows. The weights absorb outgoing degrees and order averaging. -/
theorem charge (μ : Mix Ω) (f g : Y → ℝ) (K u : ℝ) (hK : 0 ≤ K)
    (q x y : T → Ω → ℝ) (w : T → ℝ) (C : Ω → ℝ)
    (hq : ∀ t i, 0 ≤ q t i) (hw : ∀ t, 0 ≤ w t)
    (den : ∀ t, 0 < max (μ.E (x t)) (μ.E (y t)))
    (paths : dist g f ≤ (∑ t, w t*(1-μ.E (q t)/max (μ.E (x t)) (μ.E (y t))))*K)
    (rounded : ∀ i, (∑ t, w t*(1-2*u*Real.sqrt (q t i)+u^2*max (x t i) (y t i))) ≤ C i) :
    dist g f ≤ μ.E C*K := by
  refine paths.trans (mul_le_mul_of_nonneg_right ?_ hK)
  refine le_trans ?_ (μ.mono rounded)
  rw [Mix.swap (f := fun t i => w t*(1-2*u*Real.sqrt (q t i)+u^2*max (x t i) (y t i)))]
  apply sum_le_sum
  intro t _
  rw [Mix.scale]
  exact mul_le_mul_of_nonneg_left (μ.envelope _ _ _ u (hq t) (den t)) (hw t)

/-- From the two endpoint tests per pure row and the outgoing TV charges
to a joint comparison for an arbitrary observation space Y. -/
theorem combine (μ : Mix Ω) (m v t l n L r R K : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) (hl : L ≤ r) (hrR : r ≤ R) (hK : 0 ≤ K)
    (a b c s d : Ω → ℝ) (p C : J → Ω → ℝ)
    (ha : μ.E a < 1) (hb : 0 ≤ μ.E b) (hab : μ.E b ≤ μ.E a)
    (hp : ∀ j, 0 ≤ μ.E (p j)) (hc : ∀ j, 0 ≤ μ.E (C j))
    (ratio : r = (μ.E a-μ.E b)/(1-μ.E b))
    (mass : ∑ j, μ.E (p j) = 1 - μ.E a - μ.E b)
    (mean : ∑ j, (μ.E (C j) - μ.E d) = 0)
    (cert : ∀ i z, z = L ∨ z = R →
      Mix.score m v t l n R (a i) (b i) (c i) (d i)
      (fun j => p j i-s i) (fun j => C j i-d i) z ≤ -1/125)
    (f g : Y → ℝ) (k : J → Y → ℝ)
    (first : dist g f ≤ μ.E c*K) (next : ∀ j, dist (k j) f ≤ μ.E (C j)*K) :
    dist (fun y => (μ.E b*g y+∑ j, μ.E (p j)*k j y)/(1-μ.E a))
      (fun y => (μ.E a*f y+∑ j, μ.E (p j)*k j y)/(1-μ.E b)) ≤ 124/125*K := by
  have rat : μ.E a = r+(1-r)*μ.E b := by
    have tmp := (eq_div_iff (sub_pos.mpr (hab.trans_lt ha)).ne').mp ratio
    linarith
  have bound := μ.contraction m v t l n r R hm hn hr hrR a b c s d p C
    (hb.trans hab) ha rat mass mean (sum_nonneg fun j _ => mul_nonneg (hp j) (hc j))
    (fun i => Mix.endpoints _ _ _ _ _ _ _ _ _ _ _ _ L r hm hl hrR
      (cert i L (.inl rfl)) (cert i R (.inr rfl)))
  refine (comparison _ _ _ f g k ha hb hab hp mass).trans ?_
  rw [← ratio]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hK)
  rw [div_mul_eq_mul_div, add_mul, mul_assoc, mul_assoc r, sum_mul]
  refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left first hb)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hr)) (sub_pos.mpr ha).le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (next j) (hp j)

end
end PC000657.Edge
#print axioms PC000657.Edge.charge
#print axioms PC000657.Edge.combine
