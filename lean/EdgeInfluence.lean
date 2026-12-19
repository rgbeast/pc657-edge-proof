module
public import EdgeIntrinsic
@[expose] public section
namespace PC000657.Edge.Intrinsic
open Finset
noncomputable section
variable {L U : Finset Vertex}

/-- A finite set of boundary incidences with one depth per incidence. -/
theorem switches (counts : CountBound) (h : U ⊆ L) (p q : Pins L)
    (D : Finset (L × exterior L)) (n : L × exterior L → ℕ)
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → p i j ≠ q i j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (far : ∀ e ∈ D, Away L U (2*n e) e.1.val) :
    dist (law h p) (law h q) ≤ ∑ e ∈ D, (124/125 : ℝ)^(n e) := by
  classical
  let mix (S : Finset (L × exterior L)) : Pins L :=
    fun i j => if (i,j) ∈ S then q i j else p i j
  have start : mix ∅ = p := by funext i j; simp [mix]
  have stop : law h (mix D) = law h q := by
    apply same
    intro i j he
    unfold mix
    split
    · rfl
    next no => exact by_contra fun ne => no (cover i j he ne)
  have chain (S : Finset (L × exterior L)) (sub : S ⊆ D) :
      dist (law h p) (law h (mix S)) ≤ ∑ e ∈ S, (124/125 : ℝ)^(n e) := by
    induction S using Finset.induction_on with
    | empty => simp [start,dist]
    | @insert e S he ih =>
      have mem := sub (mem_insert_self e S)
      have one : One e.1.val (mix S) (mix (insert e S)) := by
        refine ⟨e.2,adj e mem,?_⟩
        intro i j _ ne
        have eq : (i,j) = e := by
          by_contra no
          apply ne
          simp [mix,no]
        subst e
        exact ⟨rfl,rfl⟩
      have last := decay counts (n e) h e.1.val e.1.property _ _ one (far e mem)
      rw [sum_insert he,add_comm]
      exact (triangle _ (law h (mix S)) _).trans
        (add_le_add (ih ((subset_insert _ _).trans sub)) last)
  rw [← stop]
  exact chain D (Subset.refl _)

/-- Intermediate pin assignments need not define admissible exterior colorings. -/
theorem many (counts : CountBound) (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (D : Finset (L × exterior L)) (n : L × exterior L → ℕ)
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → s j ≠ t j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (far : ∀ e ∈ D, Away L U (2*n e) e.1.val) :
    marginalTV h s t ≤ ∑ e ∈ D, (124/125 : ℝ)^(n e) := by
  have v := switches counts h (fun _ => s) (fun _ => t) D n cover adj far
  rw [law_eq h s hs,law_eq h t ht] at v
  exact v

end
end PC000657.Edge.Intrinsic
#print axioms PC000657.Edge.Intrinsic.many
