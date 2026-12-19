module
public import EdgeSparse
public import EdgeArity
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p : Pins L}

abbrev RestMap (v : L) := Coloring (L.erase v.val)
abbrev child (i : ↥(children v)) : ↥(L.erase v.val) := ⟨i.val,childSub v i.property⟩

def outside (v : L) (σ : RestMap v) : RestMap v :=
  fun i => if i.val ∈ children v then 0 else σ i

def fixOutside (p : Pins L) (v : L) (r : RestMap v) :=
  (base p v).filter fun σ => outside v σ = r

def paint (v : L) (r : RestMap v) (x : Word v) : RestMap v :=
  fun i => if hi : i.val ∈ children v then x ⟨_,hi⟩ else r i

def blocked (p : Pins L) (v : L) (r : RestMap v) (i : ↥(children v)) (z : Vertex) :=
  if h : z ∈ L.erase v.val then r ⟨_,h⟩ else atSlot (after p v 0) (child i) z

def options (p : Pins L) (v : L) (r : RestMap v) (i : ↥(children v)) :=
  univ \ ((neighbors i.val).erase v.val).image (blocked p v r i)

theorem two (p : Pins L) (v : L) (r : RestMap v) (i : ↥(children v)) :
    2 ≤ (options p v r i).card := by
  have h : v.val ∈ neighbors i.val := nearby (child_level i)
  have le := card_image_le (s := (neighbors i.val).erase v.val) (f := blocked p v r i)
  rw [card_erase_of_mem h,four] at le
  rw [options,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem apart (i : ↥(children v)) {z : Vertex} (h : latticeDistance i.val z = 1) :
    z ∉ children v := by
  intro hz
  exact levels_differ (z := v.val) h ((child_level i).trans (child_level ⟨z,hz⟩).symm)

theorem permitted {r : RestMap v} {σ : RestMap v} (hσ : σ ∈ fixOutside p v r)
    (i : ↥(children v)) : σ (child i) ∈ options p v r i := by
  obtain ⟨hb,rfl⟩ := mem_filter.mp hσ
  obtain ⟨_,hi,hp⟩ := mem_filter.mp hb
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rintro h
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  obtain ⟨ne,hn⟩ := mem_erase.mp hz
  have adj := neighbor_step hn
  by_cases hz : z ∈ L.erase v.val
  · apply hi (child i) ⟨z,hz⟩ adj
    simpa [blocked,hz,outside,apart i adj] using e.symm
  have ext : z ∈ exterior (L.erase v.val) := ⟨hz,i.val,(child i).property,adj⟩
  apply hp (child i) ⟨z,ext⟩ adj ne
  simpa [blocked,hz,atSlot,ext] using e.symm

theorem paint_mem {r : RestMap v} (hr : r ∈ (base p v).image (outside v))
    (x : Word v) (hx : ∀ i, x i ∈ options p v r i) :
    paint v r x ∈ fixOutside p v r := by
  obtain ⟨σ,hs,rfl⟩ := mem_image.mp hr
  obtain ⟨_,hi,hp⟩ := mem_filter.mp hs
  have inner (i : ↥(children v)) (j : ↥(L.erase v.val)) (e : latticeDistance i.val j.val = 1) :
      x i ≠ paint v (outside v σ) x j := by
    intro eq
    apply (mem_sdiff.mp (hx i)).2
    refine mem_image.mpr ⟨j.val,mem_erase.mpr ⟨(mem_erase.mp j.property).1,nearby e⟩,?_⟩
    simpa [paint,blocked,j.property,apart i e] using eq.symm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
  · intro i j e
    by_cases a : i.val ∈ children v
    · rw [paint,dite_eq_left a]
      exact inner ⟨_,a⟩ j e
    by_cases b : j.val ∈ children v
    · exact (show paint v (outside v σ) x j ≠ paint v (outside v σ) x i by
        rw [paint,dite_eq_left b]; exact inner ⟨_,b⟩ i (rev e)).symm
    simpa [paint,outside,a,b] using hi i j e
  · intro i z adj ne
    by_cases a : i.val ∈ children v
    · rw [paint,dite_eq_left a]
      intro eq
      apply (mem_sdiff.mp (hx ⟨_,a⟩)).2
      refine mem_image.mpr ⟨z.val,mem_erase.mpr ⟨ne,nearby adj⟩,?_⟩
      simpa [blocked,z.property.1,atSlot,z.property,child] using eq.symm
    simpa [paint,outside,a] using hp i z adj ne
  funext i
  by_cases a : i.val ∈ children v <;> simp [paint,outside,a]

def restrictColor (p : Pins L) (v : L) (r : RestMap v) (D : Finset (Fin 5)) :=
  (fixOutside p v r).filter fun σ => ∀ i : ↥(children v), σ (child i) ∉ D

theorem product {r : RestMap v} (hr : r ∈ (base p v).image (outside v))
    (D : Finset (Fin 5)) :
    (restrictColor p v r D).card = ∏ i, (options p v r i \ D).card := by
  rw [← Fintype.card_piFinset]
  apply card_bij (fun σ _ i => σ (child i))
  · intro σ h
    obtain ⟨hs,avoid⟩ := mem_filter.mp h
    exact Fintype.mem_piFinset.mpr fun i => mem_sdiff.mpr ⟨permitted hs i,avoid i⟩
  · intro σ h τ k same
    funext i
    by_cases a : i.val ∈ children v
    · exact congrFun same ⟨_,a⟩
    have e := (mem_filter.mp (mem_filter.mp h).1).2.trans (mem_filter.mp (mem_filter.mp k).1).2.symm
    simpa [outside,a] using congrFun e i
  · intro x hx
    have ok (i) := mem_sdiff.mp (Fintype.mem_piFinset.mp hx i)
    have paint_eq (i : ↥(children v)) : paint v r x (child i) = x i := by
      simp [paint,i.property]
    refine ⟨paint v r x,mem_filter.mpr ⟨paint_mem hr x (fun i => (ok i).1),?_⟩,funext paint_eq⟩
    intro i
    rw [paint_eq]
    exact (ok i).2

def layers (p : Pins L) (v : L) := (base p v).image (outside v)

theorem aggregate (p : Pins L) (v : L) (D : Finset (Fin 5)) :
    (∑ r ∈ layers p v, ∏ i, (options p v r i \ D).card) =
      ((base p v).filter fun σ => ∀ i : ↥(children v), σ (child i) ∉ D).card := by
  let A := (base p v).filter fun σ => ∀ i : ↥(children v), σ (child i) ∉ D
  have eq (r : RestMap v) : restrictColor p v r D = A.filter (fun σ => outside v σ = r) := by
    ext σ
    simp only [A,restrictColor,fixOutside,mem_filter]
    tauto
  calc
    _ = ∑ r ∈ layers p v, (A.filter fun σ => outside v σ = r).card :=
      sum_congr rfl fun r hr => (product hr D).symm.trans (congrArg card (eq r))
    _ = A.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      apply congrArg card
      exact filter_true_of_mem fun σ hs => mem_image_of_mem (outside v) (mem_filter.mp hs).1

theorem sum_base (p : Pins L) (v : L) :
    (∑ r ∈ layers p v, ∏ i, (options p v r i).card) = (base p v).card := by
  simpa using aggregate p v ∅

theorem sum_after (p : Pins L) (v : L) (a : Fin 5) :
    (∑ r ∈ layers p v, ∏ i, (options p v r i \ {a}).card) =
      (configurations (after p v a)).card := by
  rw [aggregate,reban p v (fun _ => a) (after p v a) (fun _ _ => rfl)]
  apply congrArg card
  ext σ
  rw [mem_filter,mem_filter]
  simp only [mem_singleton]
  rfl

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.sum_after
