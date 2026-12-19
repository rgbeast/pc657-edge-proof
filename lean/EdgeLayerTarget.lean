module
public import EdgeRefined
public import EdgeLayerSound
public import EdgeWingPrune
public import EdgeSharedParams
public import EdgeSingleParams
public import EdgeCenterParams
@[expose] public section
namespace PC000657.Edge.Refined

theorem layer_case (ok : Wing.Layers.check Wing.Layers.Run.bs = true) :
    CaseBound (Wing.K 2) := by
  intro L v y p q edge fit r lo hi
  obtain ⟨b,hb,hm,hn,lower,upper⟩ := chain_cover Wing.Layers.Run.covered (by decide)
    (r := r) (by simpa using lo) hi
  have witness := witness_of_tables (L := L) (tables_of_fixed (Wing.Layers.sound ok hb hm hn))
  obtain ⟨o,ν,orders,rows⟩ := witness v y p q edge fit
  refine ⟨o,ν,orders,b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,
    b.lo/1000,b.hi/1000,170/100,?_,?_,lower,upper,?_⟩
  · exact div_pos (by exact_mod_cast hm) (by norm_num)
  · exact div_pos (by exact_mod_cast hn) (by norm_num)
  · simpa using rows

theorem layer_target
    (diags : Shared.check Shared.Run.U Shared.Run.bs = true)
    (single : OneDiag.check OneDiag.Run.U OneDiag.Run.bs = true)
    (center : Center.check Center.Run.U Center.Run.bs = true)
    (w2 : Wing.Layers.check Wing.Layers.Run.bs = true)
    (w3 : Wing.fast 3 170 panels3 Pool.pool11 = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ)) :=
  ⟨_,_,by norm_num,div_pos (Real.log_pos (by norm_num)) (by norm_num),
    joint_cases ⟨_,_,Private.Child.C321.covered,Private.Child.C321.verified⟩
      ⟨_,_,Shared.Run.covered,diags⟩ ⟨_,_,OneDiag.Run.covered,single⟩
      ⟨_,_,Center.Run.covered,center⟩ pairs_complete (layer_case w2) (from_wing3 (Wing.fast_sound w3))⟩

end PC000657.Edge.Refined
#print axioms PC000657.Edge.Refined.layer_target
