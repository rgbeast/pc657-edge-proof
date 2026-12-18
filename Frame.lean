module
public import Physical
@[expose] public section
namespace PC000657.Strip.Domino
open Finset
open Tables (W C allowedOutput)
variable {L : Finset Vertex} (D : Domino L)

structure FarSite where
  u : scope L
  out : u.val ∉ D.block
  nv : u.val ≠ D.v.val
  nz : u.val ≠ D.z.val

structure Frame where
  cap : exterior L
  l : D.FarSite
  base : D.z.val ∈ L → exterior L
  r : D.z.val ∈ L → D.FarSite
  cc : latticeDistance cap.val D.c.val = 1
  dd : ∀ h, latticeDistance (base h).val D.d.val = 1
  lr : ∀ h, latticeDistance l.u.val (r h).u.val = 1
  top : ∀ y : scope L, latticeDistance D.v.val y.val = 1 ↔
    y = D.z ∨ y = rim cap ∨ y = inside D.p ∨ y = l.u
  bot : ∀ h : D.z.val ∈ L, ∀ y : scope L, latticeDistance D.z.val y.val = 1 ↔
    y = inside D.v ∨ y = rim (base h) ∨ y = inside D.q ∨ y = (r h).u

variable {D}
namespace FarSite
def color (A : D.FarSite) (s : Coloring (exterior L)) (a : Coloring D.rest) : C :=
  if h : A.u.val ∈ L then a ⟨_,mem_sdiff.mpr ⟨h,A.out⟩⟩ else s ⟨_,A.u.property.resolve_left h⟩

lemma value (A : D.FarSite) (s : Coloring (exterior L)) (σ : Coloring L) :
    A.color s (D.eraseBoth (proj D.restrict σ)) = extendColoring s σ A.u := by
  unfold color extendColoring
  split
  · simp [eraseBoth,A.nv,A.nz,proj,restrict₂]
  · rfl
end FarSite

namespace Frame
variable (F : D.Frame) (s : Coloring (exterior L))

def baseColor := if h : D.z.val ∈ L then s (F.base h) else s ⟨_,D.z.property.resolve_left h⟩

def look (a : Coloring D.rest) : W :=
  (F.l.color s a, if h : D.z.val ∈ L then (F.r h).color s a else 0)

lemma properPins (hs : (extensions s).Nonempty) (i j : exterior L)
    (e : latticeDistance i.val j.val = 1) : s i ≠ s j := by
  obtain ⟨σ,hσ⟩ := hs
  simpa only [ext] using (mem_extensions_iff ..).mp hσ (rim i) (rim j) e

lemma valid (a : D.Y s) :
    allowedOutput (decide (D.z.val ∈ L)) (s F.cap) (F.baseColor s)
      (F.look s (D.tailKey s a)) (D.word s a.val) := by
  obtain ⟨σ,hσ⟩ := a.property
  obtain ⟨hσ,e⟩ := mem_filter.mp hσ
  have ok := (mem_extensions_iff ..).mp hσ
  have top (y : scope L) := fun h => ok (inside D.v) y ((F.top y).mpr h)
  have vz := top D.z (Or.inl rfl)
  have vc := top (rim F.cap) (Or.inr (Or.inl rfl))
  have vl := top F.l.u (Or.inr (Or.inr (Or.inr rfl)))
  unfold allowedOutput tailKey word look baseColor
  rw [← e,FarSite.value]
  simp only [inn,ext,D.out] at vz vc vl
  refine ⟨vz,vc,vl,?_⟩
  by_cases hz : D.z.val ∈ L
  · have low (y : scope L) := fun h => ok D.z y ((F.bot hz y).mpr h)
    have zb := low (rim (F.base hz)) (Or.inr (Or.inl rfl))
    have zr := low (F.r hz).u (Or.inr (Or.inr (Or.inr rfl)))
    simp only [ext,D.out] at zb zr
    simp only [hz,decide_true,ite_true,dite_true,FarSite.value]
    exact ⟨zb,zr,ok _ _ (F.lr hz)⟩
  · simp [hz,bottom]


lemma restore (a : D.Y s) (w : W)
    (hw : allowedOutput (decide (D.z.val ∈ L)) (s F.cap) (F.baseColor s)
      (F.look s (D.tailKey s a)) w) :
    ∃ y : D.Y s, D.word s y.val = w ∧ D.tailKey s y = D.tailKey s a := by
  obtain ⟨σ,hσ⟩ := a.property
  obtain ⟨hσ,eq⟩ := mem_filter.mp hσ
  have ok := (mem_extensions_iff ..).mp hσ
  let r : Coloring L := fun x =>
    if x.val = D.v.val then w.1 else if x.val = D.z.val then w.2 else σ x
  have rv : extendColoring s r (inside D.v) = w.1 := by simp [inn,r]
  have off (x : scope L) (hv : x.val ≠ D.v.val) (hz : x.val ≠ D.z.val) :
      extendColoring s r x = extendColoring s σ x := by
    unfold extendColoring; split <;> simp only [r,hv,hz,ite_false]
  unfold allowedOutput baseColor look tailKey at hw
  rw [← eq,FarSite.value] at hw
  obtain ⟨ne,cap,l,rest⟩ := hw
  have rz : extendColoring s r D.z = w.2 := by
    by_cases hz : D.z.val ∈ L
    · simp only [extendColoring,dite_eq_left hz,r,D.zv,ite_false,ite_true]
    · simp [hz] at rest
      simp [extendColoring,hz,rest]
  have check (x y : scope L) (hx : x.val ∉ D.block) (hy : y.val ∉ D.block)
      (adj : latticeDistance x.val y.val = 1) :
      extendColoring s r x ≠ extendColoring s r y := by
    have near (u v : scope L) (hv : v.val ∉ D.block) (e : latticeDistance u.val v.val = 1)
        (h : u.val = D.v.val ∨ (u.val = D.z.val ∧ D.z.val ∈ L)) :
        extendColoring s r u ≠ extendColoring s r v := by
      rcases h with a|⟨a,b⟩
      · have t : u = inside D.v := Subtype.ext a
        subst u
        rw [rv]
        rcases (F.top v).mp e with rfl|rfl|rfl|rfl
        · rwa [rz]
        · rwa [ext]
        · exact (hv (mem_insert_self ..)).elim
        · rwa [off _ F.l.nv F.l.nz]
      · have t : u = D.z := Subtype.ext a
        subst u
        rw [rz]
        simp only [dite_eq_left b,decide_eq_true b,ite_true,FarSite.value] at rest
        rcases (F.bot b v).mp e with rfl|rfl|rfl|rfl
        · rw [rv]; exact ne.symm
        · rw [ext]; exact rest.1
        · exact (hv (mem_insert_of_mem (mem_singleton_self _))).elim
        · rw [off _ (F.r b).nv (F.r b).nz]; exact rest.2.1
    have keep (u : scope L) (h : ¬ (u.val = D.v.val ∨ (u.val = D.z.val ∧ D.z.val ∈ L))) :
        extendColoring s r u = extendColoring s σ u := by
      by_cases h1 : u.val ∈ L
      · exact off u (fun e => h (.inl e)) (fun e => h (.inr ⟨e,e ▸ h1⟩))
      · simp [extendColoring,h1]
    by_cases a : x.val = D.v.val ∨ (x.val = D.z.val ∧ D.z.val ∈ L)
    · exact near x y hy adj a
    by_cases b : y.val = D.v.val ∨ (y.val = D.z.val ∧ D.z.val ∈ L)
    · exact (near y x hx (rev adj) b).symm
    rw [keep x a,keep y b]
    exact ok _ _ adj
  obtain ⟨τ,hτ,eτ⟩ := fill s r D.block
    (insert_subset D.p.property (singleton_subset_iff.mpr D.q.property)) check
  have same : proj D.restrict τ = proj D.restrict r := by
    funext x
    exact eτ ⟨_,(mem_sdiff.mp x.property).1⟩ (mem_sdiff.mp x.property).2
  refine ⟨⟨proj D.restrict τ,τ,mem_filter.mpr ⟨hτ,rfl⟩⟩,?_,?_⟩
  · change D.word s (proj D.restrict τ) = w
    rw [same]
    apply Prod.ext
    · rw [inn] at rv; exact rv
    · rw [D.out] at rz; exact rz
  · change D.eraseBoth (proj D.restrict τ) = D.eraseBoth a.val
    rw [same,← eq]
    funext x
    by_cases hv : x.val = D.v.val
    · simp [eraseBoth,hv]
    by_cases hz : x.val = D.z.val
    · simp [eraseBoth,hz]
    simp only [eraseBoth,hv,hz,proj,restrict₂,r,or_self,ite_false]

def plan (hs : (extensions s).Nonempty) : D.Plan s where
  full := decide (D.z.val ∈ L)
  t := s F.cap
  b := F.baseColor s
  ht := properPins s hs _ _ F.cc
  hb := by
    intro h
    have hz := of_decide_eq_true h
    unfold baseColor
    rw [dite_eq_left hz]
    exact properPins s hs _ _ (F.dd hz)
  future := F.look s
  dummy := by
    intro u h
    simp [look,of_decide_eq_false h]
  legal := F.valid s
  extend := F.restore s

end Frame
end PC000657.Strip.Domino
#print axioms PC000657.Strip.Domino.Frame.plan
