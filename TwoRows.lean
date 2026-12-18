module
public import Columns
@[expose] public section
namespace PC000657.Strip
open Finset
variable {L U V : Finset Vertex}

lemma project_tv (i : V ⊆ L) (j : U ⊆ V) (s t : Coloring (exterior L)) :
    marginalTV (j.trans i) s t ≤ marginalTV i s t := by
  have mass (u : Coloring (exterior L)) (η : Coloring U) :
      marginalMass (j.trans i) u η =
        ∑ b : Coloring V with proj j b = η, marginalMass i u b := by
    simp only [mass_eq, fiber, ← sum_div, ← Nat.cast_sum]
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_filter,mem_univ,true_and]
    rfl
  unfold marginalTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_fiberwise (univ : Finset (Coloring V)) (proj j)]
  apply sum_le_sum
  intro η _
  rw [mass s,mass t,← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

/-- A local statement with the same exterior convention as the challenge. -/
def InBand (L : Finset Vertex) (b : ℤ) (w : ℕ) :=
  ∀ x ∈ L, b ≤ x.2 ∧ x.2 < b + w

def ColumnBound (w : ℕ) (ρ : ℝ) : Prop :=
  ∀ (L : Finset Vertex) (o : Bool) (a b : ℤ),
    (∀ x ∈ L, a ≤ col o x) → InBand L b w →
    ∀ (s t : Coloring (exterior L)), (extensions s).Nonempty → (extensions t).Nonempty →
    (∀ z : exterior L, a ≤ col o z.val → s z = t z) →
    marginalTV (sdiff_subset : L \ slice L o a ⊆ L) s t ≤ ρ

/-- Advance by two columns per factor, including the first output column. -/
theorem tail_of_column {w : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ) (localStep : ColumnBound w ρ)
    (o : Bool) (n : ℕ) (a b : ℤ) (h : U ⊆ L)
    (hl : ∀ x ∈ L, a ≤ col o x) (hr : InBand L b w)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (agree : ∀ z : exterior L, a ≤ col o z.val → s z = t z)
    (far : ∀ x ∈ U, a+2*(n:ℤ) ≤ col o x+1) :
    marginalTV h s t ≤ ρ^n := by
  induction n generalizing a L s t with
  | zero => simpa using marginalTV_le_one h s t hs ht
  | succ n ih =>
    let S := slice L o a
    have cb := localStep L o a b hl hr s t hs ht agree
    by_cases nz : n = 0
    · subst n
      have k : U ⊆ L \ S := by
        intro x hx
        refine mem_sdiff.mpr ⟨h hx,fun he => ?_⟩
        have := (mem_filter.mp he).2
        have := far x hx
        omega
      rw [pow_one]
      exact (project_tv sdiff_subset k s t).trans cb
    let P := L.filter fun x => col o x < a+2
    have sub : P ⊆ L := filter_subset ..
    have k : U ⊆ L \ P := by
      intro x hx
      have := far x hx
      exact mem_sdiff.mpr ⟨h hx,fun he => by have := (mem_filter.mp he).2; omega⟩
    have next (x) (hx : x ∈ L \ P) : a+2 ≤ col o x :=
      le_of_not_gt fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    have outside (z) (hz : z ∈ exterior (L \ P)) : a+1 ≤ col o z := by
      obtain ⟨_,x,hx,he⟩ := hz
      have := step_col o he
      have := next x hx
      omega
    have hidden (z : exterior (L \ P)) : z.val ∉ S := by
      intro he
      have := (mem_filter.mp he).2
      have := outside _ z.property
      omega
    have common (z : exterior L) (hz : z.val ∈ exterior (L \ P)) : s z = t z :=
      agree z (by have := outside _ hz; omega)
    have later (u v : Coloring (exterior (L \ P))) (hu : (extensions u).Nonempty)
        (hv : (extensions v).Nonempty) (he : ∀ z : exterior (L \ P), z.val ∉ P → u z = v z) :
        marginalTV k u v ≤ ρ^n := by
      refine ih (a+2) k next (fun x hx => hr x (mem_sdiff.mp hx).1) u v hu hv ?_ ?_
      · exact fun z hz => he z (fun hp => (not_lt.mpr hz) (mem_filter.mp hp).2)
      · intro x hx
        have := far x hx
        omega
    rw [pow_succ]
    exact (cut s t hs sub k S hidden common _ later ht).trans
      (mul_le_mul_of_nonneg_left cb (pow_nonneg pos _))

/-- Remove the band containing all possible neighbors of the defect.
The starting region may have sites on both sides of the observation. -/
lemma directional_of_column {w : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ) (localStep : ColumnBound w ρ)
    (o : Bool) (n : ℕ) (b : ℤ) (h : U ⊆ L) (hr : InBand L b w)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : Vertex) (ha : AgreeOff s t y)
    (far : ∀ x ∈ U, col o y + 1 + 2*(n:ℤ) ≤ col o x) :
    marginalTV h s t ≤ ρ^n := by
  by_cases e : n = 0
  · subst n; simpa using marginalTV_le_one h s t hs ht
  let a := col o y + 2
  let P := L.filter (fun x => col o x < a)
  have sub : P ⊆ L := filter_subset ..
  have k : U ⊆ L \ P := by
    intro x hx
    have := far x hx
    exact mem_sdiff.mpr ⟨h hx,fun hp => by have := (mem_filter.mp hp).2; unfold a at *; omega⟩
  have next (x) (hx : x ∈ L \ P) : a ≤ col o x :=
    le_of_not_gt fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
  have common (z : exterior L) (hz : z.val ∈ exterior (L \ P)) : s z = t z := by
    obtain ⟨_,x,hx,he⟩ := hz
    apply ha
    intro ey
    have hh := step_col o he
    rw [ey] at hh
    have le : col o y + 2 ≤ col o x := next x hx
    omega
  have later (u v : Coloring (exterior (L \ P))) (hu : (extensions u).Nonempty)
      (hv : (extensions v).Nonempty) (he : ∀ z : exterior (L \ P), z.val ∉ P → u z = v z) :
      marginalTV k u v ≤ ρ^n := by
    refine tail_of_column pos localStep o n a b k next (fun x hx => hr x (mem_sdiff.mp hx).1) u v hu hv ?_ ?_
    · exact fun z hz => he z (fun hp => (not_lt.mpr hz) (mem_filter.mp hp).2)
    · intro x hx
      have := far x hx
      unfold a
      omega
  refine (cut s t hs sub k ∅ (fun _ => notMem_empty _) common _ later ht).trans ?_
  exact mul_le_of_le_one_right (pow_nonneg pos _) (marginalTV_le_one _ _ _ hs ht)

/-- Fixed-width SSM for the exact marginals of PC-657. Holes are permitted. -/
theorem band_ssm {w : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ) (localStep : ColumnBound w ρ)
    (b : ℤ) (h : U ⊆ L) (hu : U.Nonempty) (hr : InBand L b w)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ (U.card : ℝ) * ρ^((distanceTo y.val hu - (w+1))/2) := by
  let n := (distanceTo y.val hu - (w+1))/2
  let B := ρ^n
  have site (W : Finset Vertex) (hw : W ⊆ L) (x : Vertex) (hx : x ∈ U)
      (k : ({x} : Finset Vertex) ⊆ W) (u v : Coloring (exterior W))
      (h₁ : (extensions u).Nonempty) (h₂ : (extensions v).Nonempty)
      (he : AgreeOff u v y.val) : marginalTV k u v ≤ B := by
    by_cases e : n = 0
    · simpa [B,e] using marginalTV_le_one k u v h₁ h₂
    have dist : distanceTo y.val hu ≤ latticeDistance y.val x :=
      min'_le _ _ (mem_image_of_mem _ hx)
    obtain ⟨_,z,hz,ez⟩ := y.property
    have r := hr z hz
    have r' := hr x (h hx)
    have hdist : 2*(n:ℤ)+w+1 ≤ (distanceTo y.val hu : ℤ) := by unfold n at *; omega
    unfold latticeDistance at dist ez
    have test : ∃ o : Bool, col o y.val + 1 + 2*(n:ℤ) ≤ col o x := by
      by_cases hxy : y.val.1 ≤ x.1
      · exact ⟨true, by simp only [col,ite_true]; omega⟩
      · exact ⟨false, by simp [col]; omega⟩
    obtain ⟨o,ho⟩ := test
    exact directional_of_column pos localStep o n b k (fun z hz => hr z (hw hz)) u v h₁ h₂ y.val he
      (fun z hz => by rw [mem_singleton.mp hz]; exact ho)
  have e := tv_le_sum h s t hs ht y.val ha (fun _ => B)
    (fun _ => pow_nonneg pos _) site
  rw [sum_const,nsmul_eq_mul] at e
  exact e

lemma old_band {b : ℤ} (hr : rows L b (b+1)) : InBand L b 2 := by
  intro x hx
  have := hr x hx
  omega

theorem half_column : ColumnBound 2 (1/2) := by
  intro W o a b hl hr
  exact column_bound o a b hl (fun x hx => by have := hr x hx; omega)

theorem tail (o : Bool) (n : ℕ) (a b : ℤ) (h : U ⊆ L)
    (hl : ∀ x ∈ L, a ≤ col o x) (hr : rows L b (b+1))
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (agree : ∀ z : exterior L, a ≤ col o z.val → s z = t z)
    (far : ∀ x ∈ U, a+2*(n:ℤ) ≤ col o x+1) :
    marginalTV h s t ≤ (1/2 : ℝ)^n :=
  tail_of_column (by norm_num) half_column o n a b h hl (old_band hr) s t hs ht agree far

lemma directional (o : Bool) (n : ℕ) (b : ℤ) (h : U ⊆ L) (hr : rows L b (b+1))
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : Vertex) (ha : AgreeOff s t y)
    (far : ∀ x ∈ U, col o y + 1 + 2*(n:ℤ) ≤ col o x) :
    marginalTV h s t ≤ (1/2:ℝ)^n :=
  directional_of_column (by norm_num) half_column o n b h (old_band hr) s t hs ht y ha far

theorem two_rows (b : ℤ) (h : U ⊆ L) (hu : U.Nonempty) (hr : rows L b (b+1))
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ (U.card : ℝ) * (1/2:ℝ)^((distanceTo y.val hu - 3)/2) :=
  band_ssm (by norm_num) half_column b h hu (old_band hr) s t hs ht y ha

end PC000657.Strip
#print axioms PC000657.Strip.tail
#print axioms PC000657.Strip.two_rows
#print axioms PC000657.Strip.band_ssm
