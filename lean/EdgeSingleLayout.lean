module
public import EdgeSingleRep
public import EdgeRetainBudget
@[expose] public section
namespace PC000657.Edge.OneDiag
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def Test := ∃ U bs, chain 0 bs = true ∧ check U bs = true
abbrev target : CaseKey := ⟨3,0,1,0,3,2,2⟩

theorem use_layout (test : Test) (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v target) : Budget p q v y := by
  obtain ⟨I⟩ := index_layout fit
  let J : Ix v := I.atPos
  have mid : I.mid = 1 := Fin.ext I.middle
  have star := I.star
  have side := I.side
  rw [mid] at star side
  have f : Frame J := ⟨star,side 0 (by decide),side 2 (by decide)⟩
  have cnt := shared_count f.star (J 0)
  have shared : sharedCount (J 1) (J 0) = 1 := by simp [sharedCount,f.left]
  have d : branch v (J 0) = 3 := I.deg 0
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (own (J 0)).card by omega)
  obtain ⟨U,bs,hc,ht⟩ := test
  refine Retain.budget J (plan J hg) f.star 2 2 U bs hc e ord ne ?_ (fun i => (I.deg i).le)
  intro r
  obtain ⟨σ,z,o,ok⟩ := rename_code J f hg r ne
  exact ⟨σ,asTable (packed J f hg r σ),z,o,represent J f hg r σ,verified J f hg r σ U bs ht ok⟩

end
end PC000657.Edge.OneDiag
#print axioms PC000657.Edge.OneDiag.use_layout
