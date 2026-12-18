import Mathlib

namespace PC000657

abbrev Vertex := ℤ × ℤ
abbrev Coloring (α : Type) := α → Fin 5

/-- The number of nearest-neighbor steps in a shortest square-lattice path. -/
def latticeDistance (x y : Vertex) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- The neighboring exterior vertices of a finite region. -/
def exterior (Λ : Finset Vertex) : Set Vertex :=
  {y | y ∉ Λ ∧ ∃ x ∈ Λ, latticeDistance x y = 1}

def extendColoring {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ)
    (x : ↥((Λ : Set Vertex) ∪ exterior Λ)) : Fin 5 :=
  if h : x.val ∈ Λ then σ ⟨x.val, h⟩
  else τ ⟨x.val, x.property.resolve_left h⟩

def ProperExtension {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ) : Prop :=
  ∀ x y : ↥((Λ : Set Vertex) ∪ exterior Λ),
    latticeDistance x.val y.val = 1 → extendColoring τ σ x ≠ extendColoring τ σ y

noncomputable def extensions {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) :
    Finset (Coloring Λ) := by
  classical
  exact Finset.univ.filter (ProperExtension τ)

theorem mem_extensions_iff {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ) :
    σ ∈ extensions τ ↔ ProperExtension τ σ := by
  classical
  simp [extensions]

/-- The mass of an assignment on `U` under the uniform law on proper extensions. -/
noncomputable def marginalMass {Λ U : Finset Vertex} (hU : U ⊆ Λ)
    (τ : Coloring (exterior Λ)) (η : Coloring U) : ℝ := by
  classical
  let agreeing := (extensions τ).filter (fun σ => Finset.restrict₂ (π := fun _ => Fin 5) hU σ = η)
  exact (agreeing.card : ℝ) / ((extensions τ).card : ℝ)

noncomputable def marginalTV {Λ U : Finset Vertex} (hU : U ⊆ Λ)
    (τ τ' : Coloring (exterior Λ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ η : Coloring U, |marginalMass hU τ η - marginalMass hU τ' η|

def distanceTo (y : Vertex) {U : Finset Vertex} (hne : U.Nonempty) : ℕ :=
  (U.image (latticeDistance y)).min' (hne.image _)

end PC000657

open PC000657 in
theorem fiveColorStrongSpatialMixing :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ)) := by sorry
