module
public import EdgeSharedBudget
@[expose] public section
namespace PC000657.Edge.Shared
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def Test := ∃ U bs, chain 0 bs = true ∧ check U bs = true

def Covered (c : CaseKey) := c = K ∨ c = K₂ ∨ c = K₃

theorem use_layout {c : CaseKey} (test : Test)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v c) (ok : Covered c) :
    Budget p q v y := by
  have k : c.k = 3 := by rcases ok with rfl|rfl|rfl <;> rfl
  have left : c.e = 1 := by rcases ok with rfl|rfl|rfl <;> rfl
  have right : c.f = 1 := by rcases ok with rfl|rfl|rfl <;> rfl
  obtain ⟨n,m,s,t,d,h,l⟩ := c
  change n = 3 at k
  subst n
  obtain ⟨I⟩ := index_layout fit
  let J : Ix v := I.atPos
  have mid : I.mid = 1 := Fin.ext (by simpa using I.middle)
  have star := I.star
  have side := I.side
  rw [mid] at star side
  have f : Frame J :=
    ⟨star,(side 0 (by exact (by decide : (0 : Fin 3) ≠ 1))).trans left,(side 2 (by exact (by decide : (2 : Fin 3) ≠ 1))).trans right⟩
  obtain ⟨U,bs,hc,ht⟩ := test
  exact shared_budget J f _ ok U bs hc ht e ord ne (fun i => (I.deg i).le)

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.use_layout
