module
public import EdgeCenterRep
public import EdgeStageBudget
@[expose] public section
namespace PC000657.Edge.Center
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def Test := ∃ U bs, chain 0 bs = true ∧ check U bs = true
abbrev target : CaseKey := ⟨3,0,1,1,2,3,3⟩

theorem use_layout (test : Test) (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v target) : Budget p q v y := by
  obtain ⟨I⟩ := index_layout fit
  let J : Ix v := I.atPos
  have mid : I.mid = 1 := Fin.ext I.middle
  have star := I.star
  have side := I.side
  rw [mid] at star side
  have f : Shared.Frame J := ⟨star,side 0 (by decide),side 2 (by decide)⟩
  have cnt := shared_count f.star (J 1)
  have shared : sharedCount (J 1) (J 1) = 2 := by simp [sharedCount,Shared.wings_eq,f.left,f.right]
  have d : branch v (J 1) = 3 := I.deg 1
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (own (J 1)).card by omega)
  obtain ⟨U,bs,hc,ht⟩ := test
  refine Timed.budget J (plan J hg) f.star 2 3 3 U bs hc e ord ne ?_ (fun i => (I.deg i).le)
  intro r
  obtain ⟨σ,z,o,ok⟩ := rename_code J f hg r ne
  exact ⟨σ,asTable (packed J f hg r σ),z,o,represent J f hg r σ,verified J f hg r σ U bs ht ok⟩

end
end PC000657.Edge.Center
#print axioms PC000657.Edge.Center.use_layout
