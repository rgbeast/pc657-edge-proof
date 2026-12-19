module
public import EdgeWingSwap
@[expose] public section
namespace PC000657.Edge.Wing
open Finset
variable {h : ℕ}

def label (w : Weights) (z : Fin 32) :=
  w 0 + 16*w 1 + (if 0 ∈ colors z then 256 else 0) + (if 1 ∈ colors z then 512 else 0)

def orient (T : FixedTable (mid h)) :=
  label (FixedTable.iarm (T.masks 0)) (T.diag 0) ≤ label (FixedTable.iarm (T.masks 2)) (T.diag 2)

theorem oriented (T : FixedTable (mid h)) (U : ℕ) :
    ∃ V : FixedTable (mid h), orient V ∧ V.verify U = T.verify U := by
  by_cases ok : orient T
  · exact ⟨T,ok,rfl⟩
  exact ⟨rev T,le_of_not_ge ok,rev_eq T U⟩

theorem representative (T : FixedTable (mid h)) (U : ℕ) :
    ∃ V : FixedTable (mid h), orient V ∧ V.canonical = true ∧ V.verify U = T.verify U := by
  classical
  let S : Set (FixedTable (mid h)) := {V | orient V ∧ V.verify U = T.verify U}
  let _ := finite_tables (mid h)
  obtain ⟨W,o,e⟩ := oriented T U
  obtain ⟨V,⟨ok,eq⟩,small⟩ := Set.exists_min_image S FixedTable.rankSum (Set.toFinite _) ⟨W,o,e⟩
  refine ⟨V,ok,?_,eq⟩
  simp only [FixedTable.canonical,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  intro a b ha hb ab
  simp only [remaining,mem_filter,other,mem_erase,mem_univ] at ha hb
  let σ := Equiv.swap a b
  obtain ⟨R,r⟩ := FixedTable.rotate V σ
    (Equiv.swap_apply_of_ne_of_ne ha.1.2.1.symm hb.1.2.1.symm)
    (Equiv.swap_apply_of_ne_of_ne ha.1.1.symm hb.1.1.symm)
    (fun x => swap_preserves _ a b x (iff_of_false ha.2 hb.2))
  apply FixedTable.sorted_pair ab r
  apply small R
  have l (i : Pos (K h)) :
      label (FixedTable.iarm (R.masks i)) (R.diag i) =
      label (FixedTable.iarm (V.masks i)) (V.diag i) := by
    have h0 := r.arm i 0
    have h1 := r.arm i 1
    have z0 := r.diag i 0
    have z1 := r.diag i 1
    rw [r.zero] at h0 z0
    rw [r.one] at h1 z1
    simp only [label,h0,h1,z0,z1]
  exact ⟨by unfold orient; rw [l,l]; exact ok,(funext (r.test U)).trans eq⟩

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.representative
