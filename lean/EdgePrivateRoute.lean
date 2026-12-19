module
public import EdgePrivateRead
@[expose] public section
namespace PC000657.Edge.Private
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {g : Site v} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (hg : g ∈ own (I 0)) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : Id p I g)

include use zero in
theorem upper_map (π : Orders K) (a : Fin 5) (n : ℕ) (u : ℝ) :
    ((mix I hg e).step (route I π) a (p v y) n).upper u i =
      CountScore.upper (F I σ i) π (σ a) n u := by
  have eq (j : ℕ) : (mix I hg e).read (avoids v ((route I π).ban a (p v y) j)) i =
      (CountScore.state (F I σ i) π (σ a) j : ℝ) / CountScore.total (F I σ i) := by
    apply Private.read_map I hg σ e use
    intro x
    simp only [decide_eq_true_eq]
    exact switch_iff I σ zero π a j x
  have com : (mix I hg e).read (fun x => avoids v ((route I π).ban a (p v y) n) x ∧
      avoids v ((route I π).ban a (p v y) (n+1)) x) i =
      (CountScore.common (F I σ i) π (σ a) n : ℝ) / CountScore.total (F I σ i) := by
    apply Private.read_map I hg σ e use
    intro x
    simp only [decide_eq_true_eq,switch_iff I σ zero,forall_and]
  simp only [StepData.upper,WordMix.step,CountScore.upper,com,eq]

include use zero in
theorem price_map (h l : ℕ) (a : Fin 5) (U : ℕ)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Key h l).deg j)
    (hz : 0 < CountScore.total (F I σ i)) (ha : σ a ∉ missing K.mask) :
    (mix I hg e).price (uniformOrders K) (routes I) (U/100) a (p v y) i ≤
      CountScore.cost (c := Key h l) (F I σ i) U (σ a) := by
  apply le_trans _ (CountScore.avg_bound (c := Key h l) _ hz U _ ha)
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
  erw [← Private.upper_map I hg σ e use zero i π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr (le (π t))

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.price_map
