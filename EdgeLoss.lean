module
public import EdgeRatio
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem mass_degree (p : Pins L) (v : L) (y : exterior L)
    (adj : latticeDistance v.val y.val = 1) (a : Fin 5) :
    ((children v).card : ℝ) * rootMass p v a ≤
      2^(children v).card * (1 - rootMass p v a) := by
  let S := (univ.erase a) \ insert (p v y) (banned p v y.val)
  have size : (children v).card ≤ S.card := by
    have hs := slot_count v y adj
    have hb : (banned p v y.val).card ≤ (slots v y.val).card := card_image_le
    have ht := card_insert_le (p v y) (banned p v y.val)
    have he := card_sdiff_add_card_inter (univ.erase a) (insert (p v y) (banned p v y.val))
    have hi := card_le_card (inter_subset_right (s₁ := univ.erase a)
      (s₂ := insert (p v y) (banned p v y.val)))
    have h4 : (univ.erase a).card = 4 := by simp
    unfold S
    omega
  have pos (i) : 0 ≤ rootMass p v i := by unfold rootMass; positivity
  have allow (i) (hi : i ∈ S) : allowed p v i := by
    have h := (mem_sdiff.mp hi).2
    simp only [mem_insert,not_or] at h
    intro z hz
    by_cases he : z.val = y.val
    · rw [show z = y from Subtype.ext he]; exact h.1
    exact (freeSlot p v y.val i).mp h.2 z hz he
  have bound := sum_le_sum (s := S) fun i hi => mass_ratio p v a i (allow i hi)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at bound
  have le : ∑ i ∈ S, rootMass p v i ≤ 1 - rootMass p v a := by
    rw [← root_total p v,← sum_erase_add _ _ (mem_univ a),add_sub_cancel_right]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => pos i)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (pos a)).trans
    (bound.trans (mul_le_mul_of_nonneg_left le (by positivity)))

theorem loss_root (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card) :
    loss p q = rootMass q v (p v y) := by
  have zero : rootMass p v (p v y) = 0 := by
    have h : ((configurations p).filter fun σ => σ v = p v y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro σ hs
      exact (show valid p σ from (mem_filter.mp hs).2).2 v y e.1
    simp [rootMass,h]
  have t : ∑ a, delta p q v a = 0 := by
    simp only [delta,sum_sub_distrib,root_total,sub_self]
  rw [← sum_erase_add _ _ (mem_univ (p v y)),lost_mass e ord,delta,zero] at t
  linarith

theorem loss_degree (e : AtEdge v y p q) :
    ((children v).card : ℝ) * loss p q ≤ 2^(children v).card * (1 - loss p q) := by
  rcases le_total (configurations p).card (configurations q).card with h|h
  · rw [loss_root e h]
    exact mass_degree _ _ _ e.1 _
  rw [loss_symm,loss_root e.flip h]
  exact mass_degree _ _ _ e.1 _

end
end PC000657.Edge
#print axioms PC000657.Edge.loss_degree
