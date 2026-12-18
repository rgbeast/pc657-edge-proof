module
public import LayerCost
@[expose] public section
namespace PC000657.Strip
open Finset
variable {L U : Finset Vertex}

lemma changes_comm (x y : Coloring U) : changes x y = changes y x := by
  ext v
  simp [changes,ne_comm]

/-- Restrict an unnormalized finite sum to the supported words. -/
lemma on_support (h : U ⊆ L) (s : Coloring (exterior L)) (f : Coloring U → ℝ)
    (zero : ∀ x, ¬(fiber h s x).Nonempty → f x = 0) :
    ∑ x : {x // (fiber h s x).Nonempty}, f x.val = ∑ x, f x := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => (fiber h s x).Nonempty) f]
  rw [sum_eq_zero (s := univ) (f := fun x : {x // ¬(fiber h s x).Nonempty} =>
    f x.val) (fun x _ => zero x.val x.property),add_zero]

/-- A coupling of the layer with small expected Hamming distance implies
a positive probability of complete agreement under maximal coupling. -/
theorem separator_overlap (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (common : Shield s t (L \ U))
    (π : {x // (fiber h s x).Nonempty} → {x // (fiber h s x).Nonempty} → ℝ)
    (nonneg : ∀ x y, 0 ≤ π x y)
    (row : ∀ x, ∑ y, π x y = marginalMass h s x.val)
    (col : ∀ y, ∑ x, π x y = marginalMass h t y.val)
    (m : ℝ) (budget : ∑ x, ∑ y, π x y * ((changes x.val y.val).card : ℝ) ≤ m) :
    marginalTV h s t ≤ 1 - Real.exp (-(8*m))/2 := by
  have rev : Shield t s (L \ U) := fun x y e z => (common x y e z).symm
  have zero (x) (hx : ¬ (fiber h s x).Nonempty) : marginalMass h s x = 0 ∧ marginalMass h t x = 0 := by
    have hy : ¬ (fiber h t x).Nonempty := fun e => hx (same_support h t s hs rev x e)
    simp [mass_eq,not_nonempty_iff_eq_empty.mp hx,not_nonempty_iff_eq_empty.mp hy]
  have ps : ∀ x : {x // (fiber h s x).Nonempty}, 0 < marginalMass h s x.val :=
    fun x => div_pos (Nat.cast_pos.mpr (card_pos.mpr x.property))
      (Nat.cast_pos.mpr (card_pos.mpr hs))
  have pt : ∀ x : {x // (fiber h s x).Nonempty}, 0 < marginalMass h t x.val :=
    fun x => div_pos (Nat.cast_pos.mpr (card_pos.mpr (same_support h s t ht common _ x.property)))
      (Nat.cast_pos.mpr (card_pos.mpr ht))
  have power (n : ℕ) : (5:ℝ)^(4*n) ≤ Real.exp (8*n) := by
    have e : (5:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      have v := Real.add_one_le_exp (1/2)
      have a : (9/4:ℝ) ≤ Real.exp 1 := by
        rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
        nlinarith
      nlinarith
    refine (pow_le_pow_left₀ (by norm_num) e (4*n)).trans ?_
    rw [← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by push_cast; ring))
  unfold marginalTV
  rw [← on_support h s _ (fun x hx => by rw [(zero x hx).1,(zero x hx).2]; simp)]
  refine Overlap.transport _ _ π (fun x y => 8 * (changes x.val y.val).card)
    ps pt ?_ ?_ nonneg row col (fun _ _ => by positivity) ?_ ?_ _ ?_
  · exact (on_support h s _ (fun x hx => (zero x hx).1)).trans (marginalMass_sum h s hs)
  · exact (on_support h s _ (fun x hx => (zero x hx).2)).trans (marginalMass_sum h t ht)
  · intro x y
    exact (mass_repair h s _ _ x.property y.property).trans
      (mul_le_mul_of_nonneg_right (power _) (ps y).le)
  · intro x y
    rw [changes_comm x.val y.val]
    exact (mass_repair h t _ _ (same_support h s t ht common _ y.property)
      (same_support h s t ht common _ x.property)).trans (mul_le_mul_of_nonneg_right (power _) (pt x).le)
  · simpa only [mul_sum, mul_left_comm (8:ℝ)] using mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 8)

end PC000657.Strip
#print axioms PC000657.Strip.separator_overlap
