module
public import EdgeSlots
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def corner (a i j : Vertex) : Vertex := (i.1+j.1-a.1,i.2+j.2-a.2)

theorem corner_symm (a i j : Vertex) : corner a i j = corner a j i := by
  simp [corner,add_comm]

theorem corner_adj {a i j : Vertex} (h : latticeDistance j a = 1) :
    latticeDistance (corner a i j) i = 1 := by
  simp only [corner,latticeDistance] at *
  omega

set_option maxHeartbeats 800000 in
theorem common_corner {a i j g : Vertex}
    (u : latticeDistance i a = 1) (w : latticeDistance j a = 1)
    (s : latticeDistance g i = 1) (t : latticeDistance g j = 1)
    (ne : i ≠ j) (ng : g ≠ a) : g = corner a i j := by
  simp only [Ne,Prod.ext_iff,corner] at ne ng ⊢
  replace u := nearby (rev u)
  replace w := nearby (rev w)
  replace s := nearby (rev s)
  replace t := nearby (rev t)
  simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at u w s t
  omega

def shared (v : L) (i j : Vertex) :=
  (grand v).filter fun g => latticeDistance g i = 1 ∧ latticeDistance g j = 1

theorem shared_eq (i j : ↥(children v)) (ne : i ≠ j) :
    shared v i.val j.val = {corner v.val i.val j.val} ∩ L.erase v.val := by
  ext g
  simp only [shared,mem_filter,mem_inter,mem_singleton]
  constructor
  · rintro ⟨hg,s,t⟩
    have h := grandSub v hg
    exact ⟨common_corner (child_level i) (child_level j) s t
      (fun eq => ne (Subtype.ext eq)) (mem_erase.mp h).1,h⟩
  rintro ⟨rfl,h⟩
  have hi := corner_adj (i := i.val) (child_level j)
  refine ⟨mem_filter.mpr ⟨h,i.val,i.property,hi⟩,hi,?_⟩
  rw [corner_symm]
  exact corner_adj (child_level i)

theorem shared_le (i j : ↥(children v)) (ne : i ≠ j) :
    (shared v i.val j.val).card ≤ 1 := by
  rw [shared_eq i j ne]
  exact (card_le_card inter_subset_left).trans (card_singleton _).le

def reach (v : L) (i : Vertex) := (neighbors i).erase v.val

theorem window (i : ↥(children v)) (S : Finset Vertex) (sub : S ⊆ reach v i.val) :
    (S ∩ L).card ≤ degree (L.erase v.val) i.val ∧
    degree (L.erase v.val) i.val + S.card ≤ 3 + (S ∩ L).card := by
  have eq : degree (L.erase v.val) i.val = (reach v i.val ∩ L).card := by
    rw [degree_eq]
    congr 1
    ext g
    simp only [mem_filter,reach,mem_inter,mem_erase]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨⟨(mem_erase.mp (grandSub v h)).1,nearby (rev (neighbor_step e))⟩,
        (mem_erase.mp (grandSub v h)).2⟩
    rintro ⟨⟨ne,h⟩,hg⟩
    have e := rev (neighbor_step h)
    exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hg⟩,i.val,i.property,e⟩,nearby e⟩
  have le := card_le_card (show S \ L ⊆ reach v i.val \ L from
    fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have h₁ := card_sdiff_add_card_inter S L
  have h₂ := card_sdiff_add_card_inter (reach v i.val) L
  have size : (reach v i.val).card = 3 := by
    rw [reach,card_erase_of_mem (nearby (child_level i)),four]
  rw [eq]
  exact ⟨card_le_card (inter_subset_inter sub (Subset.refl _)),by omega⟩

def flag (v : L) (i j : Vertex) := (shared v i j).card

theorem flag_symm (v : L) (i j : Vertex) : flag v i j = flag v j i := by
  simp only [flag,shared,and_comm]

theorem flag_degree (i j : ↥(children v)) :
    flag v i.val j.val ≤ degree (L.erase v.val) i.val := by
  rw [degree_eq]
  apply card_le_card
  intro g h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,nearby (mem_filter.mp h).2.1⟩

theorem flag_single (i j : ↥(children v)) (ne : i ≠ j)
    (h : corner v.val i.val j.val ≠ v.val) :
    flag v i.val j.val = ({corner v.val i.val j.val} ∩ L : Finset Vertex).card := by
  rw [flag,shared_eq i j ne]
  congr 1
  ext g
  simp only [mem_inter,mem_singleton,mem_erase]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,e.1.symm ▸ h,e.2⟩⟩

theorem wing_range (i j : ↥(children v)) (ne : i ≠ j)
    (h : corner v.val i.val j.val ≠ v.val) :
    degree (L.erase v.val) i.val ≤ 2 + flag v i.val j.val := by
  have sub : {corner v.val i.val j.val} ⊆ reach v i.val :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨h,nearby (rev (corner_adj (child_level j)))⟩)
  have le := (window i _ sub).2
  rw [card_singleton] at le
  rw [flag_single i j ne h]
  omega

end
end PC000657.Edge
#print axioms PC000657.Edge.shared_eq
#print axioms PC000657.Edge.wing_range
