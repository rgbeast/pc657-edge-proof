module
public import EdgeSingleAll
public import EdgeHybridTarget
@[expose] public section
namespace PC000657.Edge

theorem OneDiag.checked : OneDiag.Test :=
  ⟨_, _, OneDiag.Run.covered, OneDiag.Run.verified⟩

-- The degree-three child shares one site with the middle child.
theorem OneDiag.budget10322 {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v ⟨3,0,1,0,3,2,2⟩) :
    Budget p q v y :=
  OneDiag.use_layout OneDiag.checked e ord ne fit

namespace Refined

theorem after_single
    (diags : Shared.check Shared.Run.U Shared.Run.bs = true)
    (center : Center.check Center.Run.U Center.Run.bs = true)
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.Layers.Hybrid.check panels3 = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ)) :=
  hybrid_target diags OneDiag.Run.verified center w2 w3

end Refined
end PC000657.Edge
#print axioms PC000657.Edge.OneDiag.budget10322
#print axioms PC000657.Edge.Refined.after_single
