module
public import Mixing
public import Overlap
@[expose] public section
namespace PC000657.Strip
open Finset
variable {L U : Finset Vertex}

/-- Disagreements on an observed set, in lattice coordinates. -/
def changes (x y : Coloring U) := U.filter fun v =>
  ∃ h : v ∈ U, x ⟨v,h⟩ ≠ y ⟨v,h⟩

lemma neighbor_bound (v : Vertex) : (neighbors v).card ≤ 4 := by
  unfold neighbors
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))

lemma same_support (h : U ⊆ L) (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (common : Shield s t (L \ U)) (x : Coloring U) (hx : (fiber h s x).Nonempty) :
    (fiber h t x).Nonempty := by
  obtain ⟨σ,hσ⟩ := hx
  obtain ⟨valid,e⟩ := mem_filter.mp hσ
  obtain ⟨r,hr,eq⟩ := repair s t ht _ sdiff_subset common σ valid
  refine ⟨r,mem_filter.mpr ⟨hr,Eq.trans ?_ e⟩⟩
  funext v
  exact eq ⟨_,h v.property⟩ (fun hv => (mem_sdiff.mp hv).2 v.property)

/-- A supported word can be changed at k sites at a cost of at most 5^(4k)
in relative probability, regardless of the shape of the observed set. -/
theorem mass_repair (h : U ⊆ L) (s : Coloring (exterior L)) (x y : Coloring U)
    (hx : (fiber h s x).Nonempty) (hy : (fiber h s y).Nonempty) :
    marginalMass h s x ≤ (5:ℝ)^(4 * (changes x y).card) * marginalMass h s y := by
  classical
  let A := changes x y
  let S := (A.biUnion neighbors) ∩ (L \ U)
  have sub : S ⊆ L \ U := inter_subset_right
  have bound : S.card ≤ 4*A.card := by
    refine (card_le_card (inter_subset_left ..)).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun v _ => neighbor_bound v)).trans ?_
    simp [mul_comm]
  have sh : Shield (pin s x) (pin s y) S := by
    intro v z adj out
    unfold pin
    split
    · rename_i hz
      by_contra diff
      exact out (mem_inter.mpr ⟨mem_biUnion.mpr ⟨z.val, mem_filter.mpr ⟨hz,hz,diff⟩,
        nearby (rev adj)⟩, v.property⟩)
    · rfl
  have hx' := fiber_card h s x hx (fun _ => True)
  have hy' := fiber_card h s y hy (fun _ => True)
  simp only [filter_true] at hx' hy'
  let i : (L \ U) \ S ⊆ L \ U := sdiff_subset
  have total : ((extensions (pin s x)).card : ℝ) ≤
      (5:ℝ)^(4*A.card) * ((extensions (pin s y)).card : ℝ) := by
    rw [← counts i, ← counts i, mul_sum]
    apply sum_le_sum
    intro η _
    have k := fiber_bound _ _ (pin_ne h s y hy) S sub sh η
    have m := k.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 5) bound))
    exact_mod_cast m
  rw [mass_eq,mass_eq,hx',hy',← mul_div_assoc]
  exact div_le_div_of_nonneg_right total (Nat.cast_nonneg _)

end PC000657.Strip
#print axioms PC000657.Strip.mass_repair
