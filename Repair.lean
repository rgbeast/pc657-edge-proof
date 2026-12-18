module
public import Solution
public import Mathlib.Data.Fintype.Card
@[expose] public section

namespace PC000657.Strip
open Finset
variable {L U : Finset Vertex}

def neighbors (x : Vertex) : Finset Vertex :=
  {(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)}

lemma nearby {x y : Vertex} (h : latticeDistance x y = 1) : y ∈ neighbors x := by
  simp only [neighbors, mem_insert, mem_singleton, Prod.ext_iff]
  unfold latticeDistance at h
  omega

lemma rev {x y : Vertex} (h : latticeDistance x y = 1) : latticeDistance y x = 1 := by
  unfold latticeDistance at *
  omega

lemma spare (x : Vertex) (f : Vertex → Fin 5) :
    ∃ a : Fin 5, ∀ y, latticeDistance x y = 1 → a ≠ f y := by
  have hn : (neighbors x).card ≤ 4 := by
    unfold neighbors
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  have hh : ¬ (univ : Finset (Fin 5)) ⊆ (neighbors x).image f := by
    intro he
    have := (card_le_card he).trans (card_image_le.trans hn)
    simp at this
  obtain ⟨a, _, ha⟩ := not_subset.mp hh
  exact ⟨a, fun y hy e => ha (mem_image.mpr ⟨y, nearby hy, e.symm⟩)⟩

/-- A partial proper assignment can be filled greedily with five colors. -/
lemma fill (s : Coloring (exterior L)) (σ : Coloring L) (S : Finset Vertex)
    (sub : S ⊆ L)
    (ok : ∀ x y : scope L, x.val ∉ S → y.val ∉ S → latticeDistance x.val y.val = 1 →
      extendColoring s σ x ≠ extendColoring s σ y) :
    ∃ r ∈ extensions s, ∀ x : L, x.val ∉ S → r x = σ x := by
  induction S using Finset.induction_on generalizing σ with
  | empty =>
    exact ⟨σ, (mem_extensions_iff ..).mpr (fun x y => ok x y (notMem_empty _) (notMem_empty _)),
      fun _ _ => rfl⟩
  | @insert v S hv ih =>
    classical
    let f (x : Vertex) := if h : x ∈ (L : Set Vertex) ∪ exterior L then
      extendColoring s σ ⟨x,h⟩ else 0
    obtain ⟨a, ha⟩ := spare v f
    let t : Coloring L := fun x => if x.val = v then a else σ x
    have val (x : scope L) : extendColoring s t x = if x.val = v then a else f x.val := by
      simp only [t, f, dite_eq_left x.property, extendColoring]
      by_cases hx : x.val ∈ L
      · simp [hx]
      · have ne : x.val ≠ v := fun e => hx (e.symm ▸ sub (mem_insert_self _ _))
        simp [hx, ne]
    have good : ∀ x y : scope L, x.val ∉ S → y.val ∉ S → latticeDistance x.val y.val = 1 →
        extendColoring s t x ≠ extendColoring s t y := by
      intro x y hx hy he
      rw [val, val]
      split <;> split
      · rename_i ex ey; simp [ex, ey, latticeDistance] at he
      · rename_i ex _
        exact ha _ (ex ▸ he)
      · rename_i _ ey
        exact (ha _ (ey ▸ rev he)).symm
      · rename_i ex ey
        simpa only [f, dite_eq_left x.property, dite_eq_left y.property] using
          ok x y (by simp [hx, ex]) (by simp [hy, ey]) he
    obtain ⟨r, hr, e⟩ := ih t ((subset_insert ..).trans sub) good
    refine ⟨r, hr, fun x hx => ?_⟩
    simp only [mem_insert, not_or] at hx
    rw [e x hx.2]
    exact ite_eq_right hx.1

def Shield (s t : Coloring (exterior L)) (S : Finset Vertex) : Prop :=
  ∀ (x : L) (y : exterior L), latticeDistance x.val y.val = 1 → x.val ∉ S → s y = t y

lemma repair (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (S : Finset Vertex) (sub : S ⊆ L) (shield : Shield s t S)
    (σ : Coloring L) (hs : σ ∈ extensions s) :
    ∃ r ∈ extensions t, ∀ x : L, x.val ∉ S → r x = σ x := by
  obtain ⟨r,hr⟩ := ht
  rw [mem_extensions_iff] at hs hr
  apply fill t σ S sub
  intro x y hx hy he
  have far (u : scope L) (hu : u.val ∉ L) :
      extendColoring t σ u = extendColoring t r u := by simp [extendColoring, hu]
  have near (u v : scope L) (hu : u.val ∈ L) (h : u.val ∉ S)
      (e : latticeDistance u.val v.val = 1) : extendColoring t σ u ≠ extendColoring t σ v := by
    have eq : extendColoring t σ v = extendColoring s σ v := by
      unfold extendColoring
      split
      · rfl
      · exact (shield ⟨_,hu⟩ _ e h).symm
    rw [eq]
    simpa only [extendColoring, dite_eq_left hu] using hs u v e
  by_cases a : x.val ∈ L
  · exact near x y a hx he
  by_cases b : y.val ∈ L
  · exact (near y x b hy (rev he)).symm
  rw [far _ a, far _ b]
  exact hr _ _ he

lemma fiber_bound (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (S : Finset Vertex) (sub : S ⊆ L) (shield : Shield s t S)
    (η : Coloring (L \ S : Finset Vertex)) :
    (fiber sdiff_subset s η).card ≤ 5^S.card * (fiber sdiff_subset t η).card := by
  have upper : (fiber sdiff_subset s η).card ≤ 5^S.card := by
    have inj : Set.InjOn (proj sub) ↑(fiber sdiff_subset s η) := by
      intro a ha b hb eq
      have e : proj (sdiff_subset : L \ S ⊆ L) a = proj sdiff_subset b :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      funext x
      by_cases hx : x.val ∈ S
      · exact congrFun eq ⟨_, hx⟩
      exact congrFun e ⟨_, mem_sdiff.mpr ⟨x.property,hx⟩⟩
    rw [← card_image_of_injOn inj]
    simpa [Coloring, Fintype.card_fun] using card_le_univ ((fiber sdiff_subset s η).image (proj sub))
  by_cases hn : (fiber sdiff_subset s η).Nonempty
  · obtain ⟨σ,hσ⟩ := hn
    obtain ⟨hs,he⟩ := mem_filter.mp hσ
    obtain ⟨r,hr,e⟩ := repair s t ht S sub shield σ hs
    have pos : (fiber sdiff_subset t η).Nonempty := by
      refine ⟨r, mem_filter.mpr ⟨hr, ?_⟩⟩
      refine Eq.trans ?_ he
      funext x
      exact e ⟨_, (mem_sdiff.mp x.property).1⟩ (mem_sdiff.mp x.property).2
    exact upper.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr pos))
  simp [not_nonempty_iff_eq_empty.mp hn]
