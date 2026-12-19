module
public import EdgeRefined
public import EdgeWingPrune
public import EdgeSharedParams
public import EdgeSingleParams
public import EdgeCenterParams
@[expose] public section
namespace PC000657.Edge.Refined

theorem kernel_target
    (diags : Shared.check Shared.Run.U Shared.Run.bs = true)
    (single : OneDiag.check OneDiag.Run.U OneDiag.Run.bs = true)
    (center : Center.check Center.Run.U Center.Run.bs = true)
    (w2 : Wing.fast 2 170 panels2 Pool.pool10 = true)
    (w3 : Wing.fast 3 170 panels3 Pool.pool11 = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ)) :=
  ⟨_,_,by norm_num,div_pos (Real.log_pos (by norm_num)) (by norm_num),
    joint_pending ⟨_,_,Shared.Run.covered,diags⟩ ⟨_,_,OneDiag.Run.covered,single⟩
      ⟨_,_,Center.Run.covered,center⟩ ⟨Wing.fast_sound w2,Wing.fast_sound w3⟩⟩

end PC000657.Edge.Refined
#print axioms PC000657.Edge.Refined.kernel_target
