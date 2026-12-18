module
public import EdgePrices
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L} {y : exterior L}

def remaining (m : ℕ) := (other 0 1).filter (fun c => c ∉ missing m)

def TableTest (e : Entry) (b : Panel) {o : ℕ} (ν : Mix (Fin o))
    (orders : Fin o → Schedule v) (T : ArmTable j) : Prop :=
  let m := e.key.mask
  ∃ (C : Fin 5 → ℝ) (s d : ℝ),
    (∀ a ∈ remaining m, 0 ≤ C a) ∧
    (∑ a : ↥(remaining m), (C a.val - d)) = 0 ∧
    (∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 →
      Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
        (T.root m 0) (T.root m 1) (C 1) d
        (fun a : ↥(remaining m) => T.root m a.val - s)
        (fun a : ↥(remaining m) => C a.val - d) z ≤ -1/125) ∧
    (∀ a, a ≠ 0 → a ∉ missing m → T.price m ν orders (e.U/100) a ≤ C a)

def TableBound (e : Entry) (b : Panel) : Prop :=
  ∀ {L : Finset Vertex} (v : L), Layout v e.key →
    ∃ (j : Kid v) (_ : Star j) (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v),
      ∀ T : ArmTable j, TableTest e b ν orders T

theorem witness_of_tables {e : Entry} {b : Panel} (test : TableBound e b) :
    WitnessRows e b := by
  intro L v y p q edge fit
  obtain ⟨layout,σ,zero,one,bans⟩ := fit
  obtain ⟨j,star,o,ν,orders,rows⟩ := test v layout
  have ne : p v y ≠ q v y := by
    intro h
    rw [h,one] at zero
    contradiction
  have use (a : Fin 5) : usable p q v a ↔ σ a ∉ missing e.key.mask :=
    (usable_iff edge ne a).trans (not_congr (bans a).symm)
  have pal (a : Fin 5) : a ∈ palette p q v y ↔ σ a ∈ remaining e.key.mask := by
    simp only [palette,remaining,mem_filter,other,mem_erase,mem_univ,use,
      ← zero,← one,Ne,EmbeddingLike.apply_eq_iff_eq]
  let τ : ↥(palette p q v y) ≃ ↥(remaining e.key.mask) := Equiv.subtypeEquiv σ pal
  refine ⟨o,ν,orders,?_⟩
  intro A
  obtain ⟨T,rep⟩ := ArmTable.represent p A star σ
  have h : T.Represents p A σ := rep
  obtain ⟨C,s,d,pos,sum,score,price⟩ := rows T
  refine ⟨fun a => C (σ a),s,d,fun a ha => pos _ ((pal a).mp ha),?_,?_,?_⟩
  · exact (Fintype.sum_equiv τ _ (fun a => C a.val - d) (fun _ => rfl)).trans sum
  · intro z hz
    specialize score z hz
    simp only [ArmTable.root_eq h use star,zero,one]
    apply le_trans _ score
    apply le_of_eq
    unfold Mix.score Mix.dual
    congr 1
    congr 1
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a ha good
  rw [ArmTable.price_eq h use star ν orders a _ zero]
  exact price _ (fun eq => ha (σ.injective (eq.trans zero.symm))) ((use a).mp good)

theorem joint_of_tables (tests : ∀ e ∈ book, ∀ b ∈ e.panels, TableBound e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_book fun e he b hb => witness_of_tables (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.witness_of_tables
#print axioms PC000657.Edge.joint_of_tables
