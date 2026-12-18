module
public import EdgeDiagonal
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem corner_inj {a i j k : Vertex} (eq : corner a i j = corner a i k) : j = k := by
  simp only [corner,Prod.ext_iff] at *
  omega

theorem middle_range (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : corner v.val i.val j.val ≠ v.val) (h' : corner v.val i.val k.val ≠ v.val) :
    let s := flag v i.val j.val + flag v i.val k.val
    s ≤ degree (L.erase v.val) i.val ∧ degree (L.erase v.val) i.val ≤ 1 + s := by
  let a := corner v.val i.val j.val
  let b := corner v.val i.val k.val
  have ab : a ≠ b := fun e => jk (Subtype.ext (corner_inj e))
  have sub : {a,b} ⊆ reach v i.val := by
    apply insert_subset
    · exact mem_erase.mpr ⟨h,nearby (rev (corner_adj (child_level j)))⟩
    exact singleton_subset_iff.mpr (mem_erase.mpr ⟨h',nearby (rev (corner_adj (child_level k)))⟩)
  have w := window i _ sub
  have eq : ({a,b} ∩ L : Finset Vertex).card =
      ({a} ∩ L : Finset Vertex).card + ({b} ∩ L : Finset Vertex).card := by
    rw [show ({a,b} ∩ L : Finset Vertex) = ({a} ∩ L) ∪ ({b} ∩ L) by
      ext; simp only [mem_inter,mem_union,mem_insert,mem_singleton]; tauto,card_union_of_disjoint]
    exact disjoint_left.mpr fun z ha hb => ab
      ((mem_singleton.mp (mem_inter.mp ha).1).symm.trans (mem_singleton.mp (mem_inter.mp hb).1))
  rw [eq,card_insert_of_notMem (by simpa using ab),card_singleton] at w
  dsimp only
  rw [flag_single i j ij h,flag_single i k ik h']
  unfold a b at w
  omega

theorem same_axis (i j : ↥(children v)) (ij : i ≠ j)
    (axis : i.val.1 = v.val.1 ↔ j.val.1 = v.val.1) : corner v.val i.val j.val = v.val := by
  have a := nearby (rev (child_level i))
  have b := nearby (rev (child_level j))
  have x : i.val ≠ j.val := fun e => ij (Subtype.ext e)
  simp only [neighbors,mem_insert,mem_singleton,Ne,Prod.ext_iff,corner] at a b x ⊢
  omega

theorem opposite_pair (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    corner v.val i.val k.val = v.val ∨ corner v.val i.val j.val = v.val ∨
    corner v.val j.val k.val = v.val := by
  by_cases e : i.val.1 = v.val.1 ↔ k.val.1 = v.val.1
  · exact Or.inl (same_axis i k ik e)
  by_cases f : i.val.1 = v.val.1 ↔ j.val.1 = v.val.1
  · exact Or.inr (Or.inl (same_axis i j ij f))
  exact Or.inr (Or.inr (same_axis j k jk (by tauto)))

end
end PC000657.Edge
#print axioms PC000657.Edge.middle_range
#print axioms PC000657.Edge.opposite_pair
