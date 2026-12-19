module
public import EdgeFreeze
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def parents (v : L) (g : ↥(grand v)) := neighbors g.val ∩ children v

def arity (v : L) (g : ↥(grand v)) := (parents v g).card

theorem neighbor_step {x z : Vertex} (h : z ∈ neighbors x) : latticeDistance x z = 1 := by
  simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at h
  unfold latticeDistance
  omega

theorem arity_pos (g : ↥(grand v)) : 0 < arity v g := by
  obtain ⟨_,i,hi,e⟩ := mem_filter.mp g.property
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨nearby e,hi⟩⟩

/-- A length-two path to g can first move horizontally toward g or
vertically toward g. An unused coordinate just gives a redundant candidate. -/
def candidates (v g : Vertex) : Finset Vertex :=
  { (if v.1 < g.1 then v.1+1 else v.1-1, v.2),
    (v.1, if v.2 < g.2 then v.2+1 else v.2-1) }

theorem arity_le (g : ↥(grand v)) : arity v g ≤ 2 := by
  have sub : parents v g ⊆ candidates v.val g.val := by
    intro i h
    obtain ⟨ng,hc⟩ := mem_inter.mp h
    have eg := neighbor_step ng
    have ev := (mem_filter.mp hc).2
    have dist := grand_level g
    simp only [candidates,mem_insert,mem_singleton,Prod.ext_iff]
    unfold latticeDistance at eg ev dist
    split_ifs <;> omega
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_singleton _).le))

theorem neighbor_bound (x : Vertex) : (neighbors x).card ≤ 4 := by
  unfold neighbors
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))

/-- Each fixed constraint occupies one of the directions outside the parents. -/
theorem available_card (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) :
    arity v g < (available p v r g).card := by
  let D := neighbors g.val \ parents v g
  let ban : Vertex → Fin 5 := fun x => if h : x ∈ farSites v then r ⟨x,h⟩ else
    if k : x ∈ exterior (L.erase v.val) then after p v 0 ⟨_,grandSub v g.property⟩ ⟨x,k⟩ else 0
  have sub : univ \ D.image ban ⊆ available p v r g := by
    intro a ha
    have no := (mem_sdiff.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro z e _ eq
      have hn : z.val ∉ farSites v := fun h => z.property.1 (farSub v h)
      have nc : z.val ∉ parents v g :=
        fun h => z.property.1 (childSub v (mem_inter.mp h).2)
      apply no
      refine mem_image.mpr ⟨z.val,mem_sdiff.mpr ⟨nearby e,nc⟩,?_⟩
      simpa [ban,hn,z.property] using eq.symm
    · intro j e eq
      have nc : j.val ∉ parents v g :=
        fun h => (mem_sdiff.mp j.property).2 (mem_union_left _ (mem_inter.mp h).2)
      apply no
      refine mem_image.mpr ⟨j.val,mem_sdiff.mpr ⟨nearby e,nc⟩,?_⟩
      simpa [ban,j.property] using eq.symm
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have h := card_image_le (s := D) (f := ban)
  unfold D at h ⊢
  rw [card_sdiff_of_subset (show parents v g ⊆ neighbors g.val from inter_subset_left)] at h
  have := neighbor_bound g.val
  have small := arity_le g
  unfold arity at *
  omega

theorem compatible_pos (x : Word v) (g : ↥(grand v)) (A : Finset (Fin 5))
    (ha : arity v g < A.card) : 0 < (A.filter (compatible v x g)).card := by
  let ban : Vertex → Fin 5 := fun i => if h : i ∈ children v then x ⟨_,h⟩ else 0
  have no : ¬ A ⊆ (parents v g).image ban := fun h =>
    (Nat.not_le_of_lt ha) ((card_le_card h).trans card_image_le)
  obtain ⟨c,hc,h⟩ := not_subset.mp no
  apply card_pos.mpr
  refine ⟨c,mem_filter.mpr ⟨hc,?_⟩⟩
  intro i e eq
  apply h
  refine mem_image.mpr ⟨i.val,mem_inter.mpr ⟨nearby e,i.property⟩,?_⟩
  simpa [ban,i.property] using eq.symm

end
end PC000657.Edge
#print axioms PC000657.Edge.arity_le
#print axioms PC000657.Edge.available_card
