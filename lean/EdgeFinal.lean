module
public import EdgeHybridTarget
public import EdgeSharedAll
public import EdgeSingleAll
public import EdgeCenterAll
public import EdgeLayerAll
public import EdgeHybridAll
@[expose] public section
open PC000657 PC000657.Edge in
theorem fiveColorStrongSpatialMixing :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ)) :=
  Refined.hybrid_target Shared.Run.verified OneDiag.Run.verified Center.Run.verified
    Wing.Layers.Run.verified Wing.Layers.Hybrid.Run.verified

#print axioms fiveColorStrongSpatialMixing
