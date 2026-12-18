module
public import EdgeTriple
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

abbrev branch (v : L) (i : ↥(children v)) := degree (L.erase v.val) i.val
abbrev link (v : L) (i j : ↥(children v)) := flag v i.val j.val

def TripleRange (e f d h l : ℕ) : Prop :=
  e ≤ 1 ∧ f ≤ e ∧ e ≤ d ∧ d ≤ 2+e ∧ e+f ≤ h ∧ h ≤ 1+e+f ∧
  f ≤ l ∧ l ≤ 2+f ∧ (e = f → d ≤ l)

def TripleShape (v : L) : Prop :=
  ∃ i j k : ↥(children v), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (children v).attach = {i,j,k} ∧ shared v i.val k.val = ∅ ∧
    TripleRange (link v i j) (link v j k) (branch v i) (branch v j) (branch v k)

theorem ordered_shape (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (all : (children v).attach = {i,j,k})
    (opp : corner v.val i.val k.val = v.val)
    (ord : link v j k ≤ link v i j) (tie : link v i j = link v j k → branch v i ≤ branch v k) :
    TripleShape v := by
  have a : corner v.val i.val j.val ≠ v.val :=
    fun h => jk (Subtype.ext (corner_inj (h.trans opp.symm)))
  have b : corner v.val k.val j.val ≠ v.val := by
    rw [corner_symm] at opp
    exact fun h => ij (Subtype.ext (corner_inj (opp.trans h.symm)))
  have empty : shared v i.val k.val = ∅ := by
    rw [shared_eq i k ik,opp]
    ext
    simp
  have m := middle_range j i k ij.symm jk ik (by rw [corner_symm]; exact a)
    (by rw [corner_symm]; exact b)
  rw [flag_symm v j.val i.val] at m
  refine ⟨i,j,k,ij,ik,jk,all,empty,shared_le i j ij,ord,flag_degree i j,
    wing_range i j ij a,m.1,?_,?_,?_,tie⟩
  · rw [add_assoc]
    exact m.2
  · rw [link,flag_symm]
    exact flag_degree k j
  · rw [link,flag_symm]
    exact wing_range k j jk.symm b

theorem orient_shape (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (all : (children v).attach = {i,j,k})
    (opp : corner v.val i.val k.val = v.val) : TripleShape v := by
  by_cases h : link v j k ≤ link v i j ∧ (link v i j = link v j k → branch v i ≤ branch v k)
  · exact ordered_shape i j k ij ik jk all opp h.1 h.2
  apply ordered_shape k j i jk.symm ik.symm ij.symm
  · rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto
  · rw [corner_symm]; exact opp
  · unfold link at *
    rw [flag_symm v j.val i.val,flag_symm v k.val j.val]
    omega
  unfold link at *
  rw [flag_symm v j.val i.val,flag_symm v k.val j.val]
  omega

theorem triple_shape (h : (children v).card = 3) : TripleShape v := by
  obtain ⟨i,j,k,ij,ik,jk,all⟩ := card_eq_three.mp (card_attach.trans h)
  rcases opposite_pair i j k ij ik jk with o|o|o
  · exact orient_shape i j k ij ik jk all o
  · apply orient_shape i k j ik ij jk.symm _ o
    rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto
  apply orient_shape j i k ij.symm jk ik _ o
  rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto

theorem branch_le (i : ↥(children v)) : branch v i ≤ 3 := by
  have h := child_slots i
  unfold branch
  omega

def PairShape (v : L) : Prop :=
  ∃ i j : ↥(children v), i ≠ j ∧ (children v).attach = {i,j} ∧
    link v i j ≤ 1 ∧ link v i j ≤ branch v i ∧ branch v i ≤ branch v j ∧ branch v j ≤ 3

theorem pair_shape (h : (children v).card = 2) : PairShape v := by
  obtain ⟨i,j,ij,all⟩ := card_eq_two.mp (card_attach.trans h)
  rcases le_total (branch v i) (branch v j) with le|le
  · exact ⟨i,j,ij,all,shared_le i j ij,flag_degree i j,le,branch_le j⟩
  exact ⟨j,i,ij.symm,all.trans (pair_comm _ _),shared_le j i ij.symm,flag_degree j i,le,branch_le i⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.triple_shape
#print axioms PC000657.Edge.pair_shape
