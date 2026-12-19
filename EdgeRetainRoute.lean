module
public import EdgeRetainMap
@[expose] public section
namespace PC000657.Edge.Retain
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (R : Plan v) (star : Star (I 1)) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : Id R p I) (T : Cut.Table K) (hT : Rep I R σ (c := K) (index R p (I 1) i) T)

include use zero hT in
theorem upper_map (π : Orders K) (a : Fin 5) (n : ℕ) (u : ℝ) :
    ((mix I R star e).step (route I π) a (p v y) n).upper u i =
      CountScore.upper (F T) π (σ a) n u := by
  have eq (j : ℕ) : (mix I R star e).read (avoids v ((route I π).ban a (p v y) j)) i =
      (CountScore.state (F T) π (σ a) j : ℝ) / CountScore.total (F T) := by
    apply Retain.read_map I R star σ e use i T hT
    intro x
    simp only [decide_eq_true_eq]
    exact switch_iff I σ zero π a j x
  have com : (mix I R star e).read (fun x => avoids v ((route I π).ban a (p v y) n) x ∧
      avoids v ((route I π).ban a (p v y) (n+1)) x) i =
      (CountScore.common (F T) π (σ a) n : ℝ) / CountScore.total (F T) := by
    apply Retain.read_map I R star σ e use i T hT
    intro x
    simp only [decide_eq_true_eq,switch_iff I σ zero,forall_and]
  simp only [StepData.upper,WordMix.step,CountScore.upper,com,eq]

include use zero hT in
theorem price_map (h l : ℕ) (a : Fin 5) (U : ℕ)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Private.Key h l).deg j)
    (hz : 0 < CountScore.total (F T)) (ha : σ a ∉ missing K.mask) :
    (mix I R star e).price (uniformOrders K) (routes I) (U/100) a (p v y) i ≤
      CountScore.cost (c := Private.Key h l) (F T) U (σ a) := by
  apply le_trans _ (CountScore.avg_bound (c := Private.Key h l) _ hz U _ ha)
  unfold WordMix.price Mix.E
  rw [← Equiv.sum_comp (Fintype.equivFin (Orders K))]
  apply sum_le_sum
  intro π _
  simp only [uniformOrders,routes,Equiv.symm_apply_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ j ∈ range K.k, _) ≤ _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro t _
  erw [← Retain.upper_map I R star σ e use zero i T hT π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr (le (π t))

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.price_map
