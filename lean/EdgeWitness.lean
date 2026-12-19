module
public import EdgeBook
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section

/-- The outstanding inequalities use the exact integer parameters in the witness.
The schedule distribution must work for all minimal lists simultaneously. -/
def WitnessRows (e : Entry) (b : Panel) : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → Fits v y p q e.key →
    ∃ (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v),
      RowTests p q v y ν orders (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000)
        (b.N/1000) (b.lo/1000) (b.hi/1000) (e.U/100)

theorem joint_of_book (tests : ∀ e ∈ book, ∀ b ∈ e.panels, WitnessRows e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_cases
  intro c hc
  rw [← book_keys] at hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have ok := List.all_eq_true.mp book_valid e he
  have chain_ok := (Bool.and_eq_true _ _ |>.mp ok).2
  intro L v y p q edge fit r lo hi
  obtain ⟨b,hb,hm,hn,lower,upper⟩ := chain_cover chain_ok (by decide)
    (r := r) (by simpa using lo) hi
  obtain ⟨o,ν,orders,rows⟩ := tests e he b hb v y p q edge fit
  refine ⟨o,ν,orders,b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,
    b.lo/1000,b.hi/1000,e.U/100,?_,?_,lower,upper,rows⟩
  · exact div_pos (by exact_mod_cast hm) (by norm_num)
  · exact div_pos (by exact_mod_cast hn) (by norm_num)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_book
