module
public import EdgeLocal
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem four (x : Vertex) : (neighbors x).card = 4 := by
  unfold neighbors
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp [Prod.ext_iff]
  all_goals omega

theorem child_set (v : L) : children v = neighbors v.val ∩ L := by
  ext x
  simp only [children,mem_filter,mem_erase,mem_inter]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    exact ⟨nearby (rev e),h⟩
  rintro ⟨h,hx⟩
  have e := rev (neighbor_step h)
  refine ⟨⟨?_,hx⟩,e⟩
  intro eq
  subst x
  simp [latticeDistance] at e

def slots (v : L) (z : Vertex) := (neighbors v.val \ L).erase z

theorem slot_count (v : L) (z : exterior L) (e : latticeDistance v.val z.val = 1) :
    (slots v z.val).card + (children v).card = 3 := by
  have h : z.val ∈ neighbors v.val \ L := mem_sdiff.mpr ⟨nearby e,z.property.1⟩
  have ht := card_sdiff_add_card_inter (neighbors v.val) L
  rw [four] at ht
  have pos := card_pos.mpr ⟨_,h⟩
  rw [slots,card_erase_of_mem h,child_set]
  omega

def atSlot (p : Pins L) (v : L) (z : Vertex) :=
  if h : z ∈ exterior L then p v ⟨_,h⟩ else 0

def banned (p : Pins L) (v : L) (z : Vertex) := (slots v z).image (atSlot p v)

theorem freeSlot (p : Pins L) (v : L) (z : Vertex) (a : Fin 5) :
    a ∉ banned p v z ↔ ∀ j : exterior L, latticeDistance v.val j.val = 1 →
      j.val ≠ z → a ≠ p v j := by
  constructor
  · intro h j adj ne eq
    apply h
    refine mem_image.mpr ⟨j.val,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨nearby adj,j.property.1⟩⟩,?_⟩
    simpa [atSlot,j.property] using eq.symm
  intro h he
  obtain ⟨x,hx,eq⟩ := mem_image.mp he
  obtain ⟨ne,hn⟩ := mem_erase.mp hx
  obtain ⟨adj,out⟩ := mem_sdiff.mp hn
  have hy : x ∈ exterior L := ⟨out,v.val,v.property,neighbor_step adj⟩
  apply h ⟨x,hy⟩ (neighbor_step adj) ne
  simpa [atSlot,hy] using eq.symm

theorem usable_iff (e : AtEdge v y p q) (ne : p v y ≠ q v y) (a : Fin 5) :
    usable p q v a ↔ a ∉ banned p v y.val := by
  rw [freeSlot]
  have eq (j : exterior L) (h : latticeDistance v.val j.val = 1) (hn : j.val ≠ y.val) :
      p v j = q v j := by
    by_contra no
    exact hn (congrArg Subtype.val (e.2 v j h no).2)
  constructor
  · rintro (hp|hq) j h hn
    · exact hp j h
    rw [eq j h hn]
    exact hq j h
  intro free
  by_cases ha : a = p v y
  · right
    intro j h
    by_cases hj : j.val = y.val
    · rw [show j = y from Subtype.ext hj,ha]
      exact ne
    rw [← eq j h hj]
    exact free j h hj
  left
  intro j h
  by_cases hj : j.val = y.val
  · rw [show j = y from Subtype.ext hj]
    exact ha
  exact free j h hj

theorem child_slots (i : ↥(children v)) :
    (slots (L := L.erase v.val) ⟨_,childSub v i.property⟩ v.val).card +
      degree (L.erase v.val) i.val = 3 :=
  slot_count ⟨_,childSub v i.property⟩
    ⟨v.val,notMem_erase _ _,i.val,childSub v i.property,child_level i⟩ (child_level i)

theorem childOK_iff (p : Pins L) (v : L) (x : Word v) :
    childOK p v x ↔ ∀ i : ↥(children v), x i ∉
      banned (after p v 0) ⟨_,childSub v i.property⟩ v.val := by
  simp only [freeSlot]
  rfl


theorem root_cases (e : AtEdge v y p q) (active : (children v).Nonempty) :
    let k := (children v).card
    let m := (banned p v y.val).card
    (k = 3 ∧ m = 0) ∨ (k = 2 ∧ m = 1) ∨ (k = 1 ∧ (m = 1 ∨ m = 2)) := by
  have hk := card_pos.mpr active
  have eq := slot_count v y e.1
  have le : (banned p v y.val).card ≤ (slots v y.val).card := card_image_le
  by_cases h : (slots v y.val).Nonempty
  · have hb : 0 < (banned p v y.val).card := card_pos.mpr (h.image _)
    dsimp
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at le eq
  dsimp
  omega

theorem incident (g : ↥(grand v)) (i : ↥(children v)) :
    i.val ∈ parents v g ↔ latticeDistance g.val i.val = 1 := by
  rw [parents,mem_inter]
  exact ⟨fun h => neighbor_step h.1,fun h => ⟨nearby h,i.property⟩⟩

theorem degree_eq (i : ↥(children v)) :
    degree (L.erase v.val) i.val =
      ((grand v).filter fun g => i.val ∈ neighbors g).card := by
  unfold degree
  congr 1
  ext g
  rw [mem_filter,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    exact ⟨mem_filter.mpr ⟨h,i.val,i.property,e⟩,nearby e⟩
  rintro ⟨h,adj⟩
  have he := neighbor_step adj
  have ne : g ≠ i.val := by
    intro eq
    subst g
    simp [latticeDistance] at he
  exact ⟨⟨ne,grandSub v h⟩,he⟩

theorem factor_eq (v : L) (x : Word v) (g : ↥(grand v)) (A : Finset (Fin 5)) :
    factor v x g A = ((A \ ((univ.filter fun i : ↥(children v) =>
      i.val ∈ parents v g).image x)).card : ℝ) := by
  unfold factor
  congr 2
  ext a
  simp only [mem_filter,mem_sdiff,mem_image,mem_univ,true_and,incident,compatible]
  exact and_congr_right fun _ => ⟨fun h ⟨i,e,eq⟩ => h i e eq.symm,
    fun h i e eq => h ⟨i,e,eq.symm⟩⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.usable_iff
#print axioms PC000657.Edge.child_slots
#print axioms PC000657.Edge.root_cases
#print axioms PC000657.Edge.degree_eq
#print axioms PC000657.Edge.factor_eq
