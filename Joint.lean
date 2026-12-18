module
public import TwoRows
@[expose] public section
namespace PC000657.Strip
open Finset
variable {Λ U P L : Finset Vertex}

def splitBlocks (hv : P ⊆ U) :
    Coloring U ≃ Coloring P × Coloring (U \ P : Finset Vertex) where
  toFun a := (proj hv a, proj sdiff_subset a)
  invFun p x := if hx : x.val ∈ P then p.1 ⟨_, hx⟩ else
    p.2 ⟨_, mem_sdiff.mpr ⟨x.property,hx⟩⟩
  left_inv a := by
    funext x
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext x
      simp [proj, restrict₂, x.property]
    · funext x
      simp [proj, restrict₂, (mem_sdiff.mp x.property).2]

lemma block_mass (hv : P ⊆ U) (h : U ⊆ Λ)
    (k : (U \ P) ⊆ Λ \ P)
    (τ : Coloring (exterior Λ)) (η : Coloring P) (a : Coloring (U \ P : Finset Vertex)) :
    marginalMass h τ ((splitBlocks hv).symm (η,a)) =
    marginalMass (hv.trans h) τ η * marginalMass k (pin τ η) a := by
  let i := hv.trans h
  have eq : fiber h τ ((splitBlocks hv).symm (η,a)) =
      (fiber i τ η).filter (fun σ => proj k (proj sdiff_subset σ) = a) := by
    ext σ
    simp only [fiber, mem_filter, Equiv.eq_symm_apply, and_assoc]
    rw [Prod.mk.injEq]
    rfl
  rw [mass_eq, eq, mass_eq, mass_eq]
  by_cases hn : (fiber i τ η).Nonempty
  · have card := fiber_card i τ η hn (fun _ => True)
    simp only [filter_true] at card
    rw [fiber_card i τ η hn (fun r => proj k r = a), card]
    have ne : ((extensions (pin τ η)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr (pin_ne i τ η hn)).ne'
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ ne]
    rfl
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

lemma tv_blocks (hv : P ⊆ U) (h : U ⊆ Λ)
    (k : (U \ P) ⊆ Λ \ P)
    (τ τ' : Coloring (exterior Λ)) (hn : (extensions τ).Nonempty)
    (D : ℝ) (hd : 0 ≤ D)
    (ht : ∀ η : Coloring P, (extensions (pin τ η)).Nonempty →
      (extensions (pin τ' η)).Nonempty → marginalTV k (pin τ η) (pin τ' η) ≤ D) :
    marginalTV h τ τ' ≤ marginalTV (hv.trans h) τ τ' + D := by
  let i := hv.trans h
  have row (η : Coloring P) := row_bound (marginalMass i τ η) (marginalMass i τ' η) D
    (marginalMass k (pin τ η)) (marginalMass k (pin τ' η))
    (marginalMass_nonneg ..) (marginalMass_nonneg ..) hd
    (marginalMass_nonneg k _) (marginalMass_nonneg k _)
    (fun hp => marginalMass_sum _ _ (support_of_ne i τ η hp))
    (fun hq => marginalMass_sum _ _ (support_of_ne i τ' η hq))
    (fun hp hq => ht η (support_of_ne i τ η hp) (support_of_ne i τ' η hq))
  have total := sum_le_sum (s := univ) (fun η _ => row η)
  rw [sum_add_distrib, ← sum_mul, marginalMass_sum i τ hn, one_mul] at total
  unfold marginalTV
  rw [← (splitBlocks hv).symm.sum_comp, Fintype.sum_prod_type]
  simp only [block_mass hv h k]
  linarith

theorem joint_band {w : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ) (localStep : ColumnBound w ρ)
    (b : ℤ) (h : U ⊆ L) (hu : U.Nonempty) (hr : InBand L b w)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ 2 * ρ^((distanceTo y.val hu - (w+1))/2) := by
  let n := (distanceTo y.val hu - (w+1))/2
  by_cases e : n = 0
  · have h1 := marginalTV_le_one h s t hs ht
    change _ ≤ 2 * ρ^n
    rw [e, pow_zero, mul_one]
    linarith
  let A := U.filter fun x => x.1 < y.val.1
  have i : A ⊆ U := filter_subset ..
  have k : U \ A ⊆ L \ A := sdiff_subset_sdiff h (Subset.refl _)
  have far (x) (hx : x ∈ U) :
      x.1 + 1 + 2*(n:ℤ) ≤ y.val.1 ∨ y.val.1 + 1 + 2*(n:ℤ) ≤ x.1 := by
    have dist : distanceTo y.val hu ≤ latticeDistance y.val x :=
      min'_le _ _ (mem_image_of_mem _ hx)
    obtain ⟨_,z,hz,ez⟩ := y.property
    have r := hr z hz
    have r' := hr x (h hx)
    have hdist : 2*(n:ℤ)+w+1 ≤ (distanceTo y.val hu : ℤ) := by unfold n at *; omega
    unfold latticeDistance at dist ez
    omega
  have left := directional_of_column pos localStep false n b (i.trans h) hr s t hs ht y.val ha
    (fun x hx => by
      obtain ⟨u,v⟩ := mem_filter.mp hx
      have := far x u
      simp [col]
      omega)
  change _ ≤ 2 * ρ^n
  rw [two_mul]
  refine (tv_blocks i h k s t hs (ρ^n) (pow_nonneg pos _) ?_).trans (add_le_add left le_rfl)
  intro η hu hv
  refine directional_of_column pos localStep true n b k (fun z hz => hr z (mem_sdiff.mp hz).1)
    _ _ hu hv y.val (pin_agree ha η) ?_
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  have ge : ¬ x.1 < y.val.1 := fun lt => v (mem_filter.mpr ⟨u,lt⟩)
  have := far x u
  simp only [col,ite_true]
  omega

/-- A bound uniform in the number of observed sites, retaining the
one-sided constant for a singleton. -/
theorem joint_two_rows (b : ℤ) (h : U ⊆ L) (hu : U.Nonempty) (hr : rows L b (b+1))
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ min (U.card : ℝ) 2 * (1/2:ℝ)^((distanceTo y.val hu - 3)/2) := by
  rcases le_total (U.card : ℝ) 2 with e | e
  · rw [min_eq_left e]
    exact two_rows b h hu hr s t hs ht y ha
  · rw [min_eq_right e]
    exact joint_band (by norm_num) half_column b h hu (old_band hr) s t hs ht y ha

end PC000657.Strip
#print axioms PC000657.Strip.joint_band
#print axioms PC000657.Strip.joint_two_rows
