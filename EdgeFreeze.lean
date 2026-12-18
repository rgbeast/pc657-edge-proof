module
public import EdgeNormalize
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def grand (v : L) := (L.erase v.val).filter fun g =>
  ∃ i ∈ children v, latticeDistance g i = 1

def farSites (v : L) := L.erase v.val \ (children v ∪ grand v)

abbrev grandSub (v : L) : grand v ⊆ L.erase v.val := filter_subset _ _
abbrev farSub (v : L) : farSites v ⊆ L.erase v.val := sdiff_subset

theorem child_level (i : ↥(children v)) : latticeDistance i.val v.val = 1 :=
  (mem_filter.mp i.property).2

theorem grand_level (g : ↥(grand v)) : latticeDistance g.val v.val = 2 := by
  obtain ⟨hg,i,hi,e⟩ := mem_filter.mp g.property
  have h := two_hops v.val i g.val (mem_filter.mp hi).2 e (mem_erase.mp hg).1
  unfold latticeDistance at *
  omega

theorem levels_differ {x y z : Vertex} (e : latticeDistance x y = 1) :
    latticeDistance x z ≠ latticeDistance y z := by
  have h := Strip.nearby e
  simp only [Strip.neighbors,mem_insert,mem_singleton,Prod.ext_iff] at h
  unfold latticeDistance
  omega

theorem grand_not_child (g : ↥(grand v)) : g.val ∉ children v := by
  intro h
  have a := grand_level g
  have b := child_level (v := v) ⟨_,h⟩
  change latticeDistance g.val v.val = 1 at b
  omega

theorem child_far (i : ↥(children v)) (z : ↥(farSites v)) :
    latticeDistance i.val z.val ≠ 1 := by
  intro e
  obtain ⟨hm,hn⟩ := mem_sdiff.mp z.property
  exact hn (mem_union_right _ (mem_filter.mpr ⟨hm,i.val,i.property,Strip.rev e⟩))

theorem classify (i : ↥(L.erase v.val)) :
    i.val ∈ children v ∨ i.val ∈ grand v ∨ i.val ∈ farSites v := by
  by_cases h : i.val ∈ children v ∪ grand v
  · exact (mem_union.mp h).imp id Or.inl
  exact .inr (.inr (mem_sdiff.mpr ⟨i.property,h⟩))

def pinOK (p : Pins L) (v : L) (i : ↥(L.erase v.val)) (a : Fin 5) :=
  ∀ z : exterior (L.erase v.val), latticeDistance i.val z.val = 1 →
    z.val ≠ v.val → a ≠ after p v 0 i z

def childOK (p : Pins L) (v : L) (x : Word v) :=
  ∀ i, pinOK p v ⟨_,childSub v i.property⟩ (x i)

def farOK (p : Pins L) (v : L) (r : Coloring (farSites v)) :=
  (∀ i, pinOK p v ⟨_,farSub v i.property⟩ (r i)) ∧
  (∀ i j, latticeDistance i.val j.val = 1 → r i ≠ r j)

def available (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) :=
  univ.filter fun a => pinOK p v ⟨_,grandSub v g.property⟩ a ∧
    ∀ j, latticeDistance g.val j.val = 1 → a ≠ r j

def compatible (v : L) (x : Word v) (g : ↥(grand v)) (a : Fin 5) : Prop :=
  ∀ i, latticeDistance g.val i.val = 1 → a ≠ x i

def choices (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v)) (g : ↥(grand v)) :=
  (available p v r g).filter (compatible v x g)

theorem base_iff (p : Pins L) (v : L) (σ : Coloring (L.erase v.val)) :
    σ ∈ base p v ↔ childOK p v (proj (childSub v) σ) ∧
      farOK p v (proj (farSub v) σ) ∧
      ∀ g, proj (grandSub v) σ g ∈ choices p v (proj (childSub v) σ) (proj (farSub v) σ) g := by
  simp only [base,mem_filter,mem_univ,true_and,choices,available]
  constructor
  · rintro ⟨hi,hp⟩
    refine ⟨fun i => hp _,⟨fun i => hp _,fun i j => hi ⟨_,farSub v i.property⟩ ⟨_,farSub v j.property⟩⟩,?_⟩
    intro g
    exact ⟨⟨hp _,fun j => hi ⟨_,grandSub v g.property⟩ ⟨_,farSub v j.property⟩⟩,
      fun i => hi ⟨_,grandSub v g.property⟩ ⟨_,childSub v i.property⟩⟩
  rintro ⟨hc,⟨hf,hr⟩,hg⟩
  have cross (i j : ↥(L.erase v.val)) (h : i.val ∈ grand v)
      (e : latticeDistance i.val j.val = 1) : σ i ≠ σ j := by
    let g : ↥(grand v) := ⟨_,h⟩
    rcases classify (v := v) j with c|a|f
    · exact (hg g).2 ⟨_,c⟩ e
    · exact False.elim (levels_differ e ((grand_level g).trans
        (grand_level (v := v) ⟨_,a⟩).symm))
    · exact (hg g).1.2 ⟨_,f⟩ e
  constructor
  · intro i j e
    rcases classify (v := v) i with c|a|f
    · have g : j.val ∈ grand v := mem_filter.mpr ⟨j.property,i.val,c,Strip.rev e⟩
      exact (cross j i g (Strip.rev e)).symm
    · exact cross i j a e
    rcases classify (v := v) j with d|b|r
    · exact False.elim (child_far (v := v) ⟨_,d⟩ ⟨_,f⟩ (Strip.rev e))
    · exact (cross j i b (Strip.rev e)).symm
    · exact hr ⟨_,f⟩ ⟨_,r⟩ e
  intro i
  rcases classify (v := v) i with c|a|f
  · exact hc ⟨_,c⟩
  · exact (hg ⟨_,a⟩).1.1
  · exact hf ⟨_,f⟩


def joinLayers (v : L) (x : Word v) (r : Coloring (farSites v)) (z : Coloring (grand v)) :
    Coloring (L.erase v.val) := fun i =>
  if h : i.val ∈ children v then x ⟨_,h⟩
  else if k : i.val ∈ grand v then z ⟨_,k⟩
  else r ⟨_,(classify (v := v) i).resolve_left h |>.resolve_left k⟩

theorem split_layers (v : L) (x : Word v) (r : Coloring (farSites v)) (z : Coloring (grand v)) :
    proj (childSub v) (joinLayers v x r z) = x ∧
    proj (farSub v) (joinLayers v x r z) = r ∧
    proj (grandSub v) (joinLayers v x r z) = z := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp [proj,restrict₂,joinLayers,i.property]
  · funext i
    have hn := (mem_sdiff.mp i.property).2
    have hc : i.val ∉ children v := fun h => hn (mem_union_left _ h)
    have hg : i.val ∉ grand v := fun h => hn (mem_union_right _ h)
    simp [proj,restrict₂,joinLayers,hc,hg]
  · funext i
    simp [proj,restrict₂,joinLayers,grand_not_child i,i.property]

def fixed (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v)) :=
  ((base p v).filter fun σ => proj (childSub v) σ = x).filter fun σ => proj (farSub v) σ = r

theorem fixed_iff (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v))
    (σ : Coloring (L.erase v.val)) :
    σ ∈ fixed p v x r ↔ proj (childSub v) σ = x ∧ proj (farSub v) σ = r ∧
      childOK p v x ∧ farOK p v r ∧ ∀ g, proj (grandSub v) σ g ∈ choices p v x r g := by
  rw [fixed,mem_filter,mem_filter,base_iff]
  constructor
  · rintro ⟨⟨h,rfl⟩,rfl⟩
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨⟨h,rfl⟩,rfl⟩

theorem fixed_card (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v))
    (hc : childOK p v x) (hr : farOK p v r) :
    (fixed p v x r).card = ∏ g, (choices p v x r g).card := by
  rw [← Fintype.card_piFinset]
  apply card_bij (fun σ _ => proj (grandSub v) σ)
  · intro σ h
    exact Fintype.mem_piFinset.mpr ((fixed_iff p v x r σ).mp h).2.2.2.2
  · intro σ h τ k eq
    obtain ⟨a,b,_⟩ := (fixed_iff p v x r σ).mp h
    obtain ⟨d,e,_⟩ := (fixed_iff p v x r τ).mp k
    funext i
    rcases classify (v := v) i with c|g|f
    · exact congrFun (a.trans d.symm) ⟨_,c⟩
    · exact congrFun eq ⟨_,g⟩
    · exact congrFun (b.trans e.symm) ⟨_,f⟩
  · intro z hz
    obtain ⟨a,b,d⟩ := split_layers v x r z
    refine ⟨joinLayers v x r z,(fixed_iff ..).mpr ⟨a,b,hc,hr,?_⟩,d⟩
    rw [d]
    exact Fintype.mem_piFinset.mp hz

def frozen (p : Pins L) (v : L) :=
  univ.filter (fun r : Coloring (farSites v) => farOK p v r)

/-- Exact count for every child word. All words use the same frozen exteriors. -/
theorem freeze (p : Pins L) (v : L) (x : Word v) :
    wordCount p v x = ∑ r ∈ frozen p v,
      if childOK p v x then ∏ g, (choices p v x r g).card else 0 := by
  have eq : ∑ r, (fixed p v x r).card = wordCount p v x := by
    unfold fixed wordCount
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← eq,frozen,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : childOK p v x ∧ farOK p v r
  · rw [ite_eq_left h.2,ite_eq_left h.1,fixed_card p v x r h.1 h.2]
  have empty : fixed p v x r = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨σ,hs⟩
    obtain ⟨_,_,hc,hr,_⟩ := (fixed_iff ..).mp hs
    exact h ⟨hc,hr⟩
  rw [empty,card_empty]
  split <;> first | rfl | split <;> first | rfl | exact False.elim (h ⟨by assumption,by assumption⟩)

end
end PC000657.Edge
#print axioms PC000657.Edge.freeze
