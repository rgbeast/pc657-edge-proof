module
public import EdgeBoth
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

variable {y : exterior L} {p q : Pins L}
def Z (p : Pins L) : ℝ := (configurations p).card

theorem zpos (p : Pins L) : 0 < Z p := by
  unfold Z
  exact_mod_cast card_pos.mpr (feasible p)

theorem am4 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (r : ℝ) :
    x*y*z*(4*r-x-y-z) ≤ r^4 := by
  let w := 4*r-x-y-z
  by_cases hw : 0 ≤ w
  · have h (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
    calc
      _ = x*y*(z*w) := by rw [mul_assoc (x*y)]
      _ ≤ ((x+y)/2)^2 * ((z+w)/2)^2 :=
        mul_le_mul (h _ _) (h _ _) (mul_nonneg hz hw) (sq_nonneg _)
      _ = ((x+y)/2 * ((z+w)/2))^2 := (mul_pow _ _ _).symm
      _ ≤ ((((x+y)/2 + (z+w)/2)/2)^2)^2 :=
        pow_le_pow_left₀ (by positivity) (h _ _) _
      _ = _ := by unfold w; ring
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hw)).trans (by positivity)

theorem tangent {A B C D : ℝ} (a : 0 < A) (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (r : ℝ) :
    A * ((1-A/B)*2+(1-B/C)*2+(1-C/D)*2) ≤ 2*r^4*D+(6-8*r)*A := by
  have h := am4 (div_pos a b).le (div_pos b c).le (div_pos c d).le r
  have eq : A/B * (B/C) * (C/D) = A/D := by field_simp
  rw [eq,div_mul_eq_mul_div,div_le_iff₀ d] at h
  linarith only [h]

theorem pinned_step (s : Schedule v) (p : Pins L) (c a : Fin 5)
    (pin : ∀ i : KidAt v, ¬ pinOK p v (child i) a)
    (le : ∀ i : KidAt v, deg i ≤ 2) (n : ℕ) (hn : n < s.n) :
    loss (s.state p c a n) (s.state p c a (n+1)) * degree (L.erase v.val) (s.site n) ≤
      (1 - Z (s.state p c a n) / Z (s.state p c a (n+1))) * 2 := by
  obtain ⟨hm,hx⟩ := s.hit n hn
  let j : KidAt v := ⟨s.site n,mem_filter.mpr ⟨hm,hx⟩⟩
  have sub := step_subset s p c a n hn j rfl (pin j)
  have rel : Z (s.state p c a n) ≤ Z (s.state p c a (n+1)) := Nat.cast_le.mpr (card_le_card sub)
  rw [loss,inter_eq_left.mpr sub,max_eq_right (Nat.cast_le.mpr (card_le_card sub))]
  exact mul_le_mul_of_nonneg_left (show (deg j : ℝ) ≤ 2 by exact_mod_cast le j)
    (sub_nonneg.mpr ((div_le_one (zpos _)).mpr rel))

theorem pinned_cost (p : Pins L) (c a : Fin 5) (k : (children v).card = 3)
    (pin : ∀ i : KidAt v, ¬ pinOK p v (child i) a)
    (le : ∀ i : KidAt v, deg i ≤ 2) (r : ℝ) :
    Z (after p v c) * (canonical v).cost p c a ≤
      2*r^4*Z (after p v a)+(6-8*r)*Z (after p v c) := by
  let s := canonical v
  let f := fun i => Z (s.state p c a i)
  have n : s.n = 3 := (Fintype.card_coe _).trans k
  obtain ⟨start,stop,_⟩ := s.step_data p c a
  have done : configurations (s.state p c a s.n) = configurations (after p v a) := by
    ext σ
    simp only [configurations,mem_filter,mem_univ,true_and,valid]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => by rw [stop i j hij]
  have h : s.cost p c a ≤ ∑ i ∈ range s.n, (1-f i/f (i+1))*2 :=
    sum_le_sum fun i hi => pinned_step s p c a pin le i (mem_range.mp hi)
  rw [n,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at h
  have h0 : f 0 = Z (after p v c) := by simp only [f,start]
  have h3 : f 3 = Z (after p v a) := by rw [← n]; simp only [f,Z,done]
  have pos (i) : 0 < f i := zpos _
  have res := (mul_le_mul_of_nonneg_left h (pos 0).le).trans
    (tangent (pos 0) (pos 1) (pos 2) (pos 3) r)
  rwa [h0,h3] at res

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.pinned_cost
