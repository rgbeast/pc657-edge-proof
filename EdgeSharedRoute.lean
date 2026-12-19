module
public import EdgeSharedMap
public import EdgeSharedScore
@[expose] public section
namespace PC000657.Edge.Shared
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (f : Frame I) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : Id p I)

include use zero in
theorem upper_map (π : Orders K) (a : Fin 5) (n : ℕ) (u : ℝ) :
    ((mix I f e).step (route I π) a (p v y) n).upper u i =
      CountScore.upper (F I f σ i) π (σ a) n u := by
  have eq (j : ℕ) : (mix I f e).read (avoids v ((route I π).ban a (p v y) j)) i =
      (CountScore.state (F I f σ i) π (σ a) j : ℝ) / CountScore.total (F I f σ i) := by
    apply Shared.read_map I f σ e use
    intro x
    simp only [decide_eq_true_eq]
    exact switch_iff I σ zero π a j x
  have com : (mix I f e).read (fun x => avoids v ((route I π).ban a (p v y) n) x ∧
      avoids v ((route I π).ban a (p v y) (n+1)) x) i =
      (CountScore.common (F I f σ i) π (σ a) n : ℝ) / CountScore.total (F I f σ i) := by
    apply Shared.read_map I f σ e use
    intro x
    simp only [decide_eq_true_eq,switch_iff I σ zero,forall_and]
    rfl
  simp only [StepData.upper,WordMix.step,CountScore.upper,com,eq]

include use zero in
theorem price_map (d : CaseKey) (ok : d = K ∨ d = K₂ ∨ d = K₃) (a : Fin 5) (U : ℕ)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Cube.key d).deg j)
    (hz : 0 < CountScore.total (F I f σ i)) (ha : σ a ∉ missing K.mask) :
    (mix I f e).price (uniformOrders K) (routes I) (U/100) a (p v y) i ≤
      cost (packed I f (index p (I 1) i) σ) U (σ a) := by
  apply le_trans _ (dominates _ d ok U _)
  have hmask : d.mask = 0 := by rcases ok with rfl|rfl|rfl <;> rfl
  have eq : CountScore.total (c := Cube.key d) (F I f σ i) = CountScore.total (F I f σ i) := by
    simp only [CountScore.total,CountScore.mass,Cube.key,hmask]
  have good : σ a ∉ missing (Cube.key d).mask := by
    change σ a ∉ missing d.mask
    rw [hmask]; exact ha
  apply le_trans _ (CountScore.avg_bound (c := Cube.key d) _ (eq.symm ▸ hz) U _ good)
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
  have same : CountScore.upper (c := Cube.key d) (F I f σ i) π (σ a) t.val (U/100) =
      CountScore.upper (F I f σ i) π (σ a) t.val (U/100) := by
    unfold CountScore.upper
    rw [eq]
    rfl
  erw [same,← Shared.upper_map I f σ e use zero i π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr (le (π t))

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.price_map
