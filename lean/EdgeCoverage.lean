module
public import EdgeMasks
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

/-- A labeling of all actual children by the occupied positions of a key. -/
inductive Layout (v : L) : CaseKey → Prop
| single (m : ℕ) (i : ↥(children v)) (cover : (children v).attach = {i}) :
    Layout v ⟨1,m,0,0,branch v i,0,0⟩
| pair (m : ℕ) (i j : ↥(children v)) (ij : i ≠ j) (cover : (children v).attach = {i,j}) :
    Layout v ⟨2,m,link v i j,0,branch v i,branch v j,0⟩
| triple (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cover : (children v).attach = {i,j,k}) (opp : shared v i.val k.val = ∅) :
    Layout v ⟨3,0,link v i j,link v j k,branch v i,branch v j,branch v k⟩

def Fits (v : L) (y : exterior L) (p q : Pins L) (c : CaseKey) : Prop :=
  Layout v c ∧ Labels (banned p v y.val) (p v y) (q v y) c.mask

theorem case_coverage (edge : AtEdge v y p q) (ne : p v y ≠ q v y)
    (ok : usable p q v (p v y)) (active : ∃ x ∈ children v, 0 < degree (L.erase v.val) x) :
    ∃ c ∈ caseKeys, Fits v y p q c := by
  have ha := (usable_iff edge ne _).mp ok
  obtain ⟨x,hx,positive⟩ := active
  let z : ↥(children v) := ⟨x,hx⟩
  change 0 < branch v z at positive
  have hz : z ∈ (children v).attach := mem_attach _ _
  rcases root_cases edge ⟨x,hx⟩ with ⟨n,size⟩|⟨n,size⟩|⟨n,size⟩
  · obtain ⟨i,j,k,ij,ik,jk,all,opp,r⟩ := triple_shape n
    have total : 0 < branch v i + branch v j + branch v k := by
      rw [all,mem_insert,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h <;> rw [h] at positive <;> omega
    have no : q v y ∉ banned p v y.val := by rw [card_eq_zero.mp size]; simp
    refine ⟨_,triple_key r total,.triple i j k ij ik jk all opp,?_⟩
    exact rename_mask (T := missing 0) ne ha (by decide) (iff_of_false no (by decide)) (size.trans (by decide))
  · obtain ⟨i,j,ij,all,a,b,c,d⟩ := pair_shape n
    obtain ⟨m,hm,lab⟩ := masks_one ne ha size
    have total : 0 < branch v i + branch v j := by
      rw [all,mem_insert,mem_singleton] at hz
      rcases hz with h|h <;> rw [h] at positive <;> omega
    exact ⟨_,pair_key hm a b c d total,.pair m i j ij all,lab⟩
  have labels : ∃ m ∈ [16,2,24,18], Labels (banned p v y.val) (p v y) (q v y) m := by
    rcases size with s|s
    · obtain ⟨m,hm,lab⟩ := masks_one ne ha s
      exact ⟨m,by simp at hm ⊢; tauto,lab⟩
    obtain ⟨m,hm,lab⟩ := masks_two ne ha s
    exact ⟨m,by simp at hm ⊢; tauto,lab⟩
  obtain ⟨m,hm,lab⟩ := labels
  obtain ⟨i,all⟩ := card_eq_one.mp (card_attach.trans n)
  rw [all,mem_singleton] at hz
  rw [← hz] at all
  exact ⟨_,single_key hm positive (branch_le z),.single m z all,lab⟩

def CaseBound (c : CaseKey) : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → Fits v y p q c →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → LocalTest p q v y r

theorem joint_of_cases (tests : ∀ c ∈ caseKeys, CaseBound c) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_local
  intro L v y p q edge ne ok active
  obtain ⟨c,hc,fit⟩ := case_coverage edge ne ok active
  exact tests c hc v y p q edge fit

end
end PC000657.Edge
#print axioms PC000657.Edge.case_coverage
#print axioms PC000657.Edge.joint_of_cases
