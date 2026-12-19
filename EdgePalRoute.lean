module
public import EdgePalRead
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}
variable (I : Ix v)

def route (π : Orders K) : Schedule v where
  n := K.k
  site n := if h : n < K.k then (I (π ⟨n,h⟩)).val else v.val
  hit n h := by
    rw [dite_eq_left h]
    exact mem_filter.mp (I (π ⟨n,h⟩)).property
  covers x hx near := by
    let i : Kid v := ⟨x,mem_filter.mpr ⟨hx,near⟩⟩
    let t := π.symm (I.symm i)
    refine ⟨t.val,t.isLt,?_⟩
    rw [dite_eq_left t.isLt]
    change (I (π t)).val = x
    simp [t,i]

theorem route_site (π : Orders K) (t : Pos K) :
    (route I π).site t.val = (I (π t)).val := by
  simp [route,t.isLt]

theorem switched (π : Orders K) (n : ℕ) (i : Pos K) :
    (∃ t < n, (route I π).site t = (I i).val) ↔ (π.symm i).val < n := by
  constructor
  · rintro ⟨t,ht,eq⟩
    by_cases h : t < K.k
    · let k : Pos K := ⟨t,h⟩
      have e : π k = i := I.injective (Subtype.ext ((route_site I π k).symm.trans eq))
      rw [← e,Equiv.symm_apply_apply]
      exact ht
    have := (π.symm i).isLt
    omega
  intro h
  exact ⟨_,h,by rw [route_site I,Equiv.apply_symm_apply]⟩

def routes (i : Fin (Fintype.card (Orders K))) :=
  route I ((Fintype.equivFin (Orders K)).symm i)

variable (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : RowId p v)

include zero in
theorem switch_iff (π : Orders K) (a : Fin 5) (n : ℕ) (x : Word v) :
    avoids v ((route I π).ban a (p v y) n) x ↔
      ∀ j, σ (x (I j)) ≠ switchColor π (σ a) n j := by
  have eq (j) : σ ((route I π).ban a (p v y) n (I j).val) = switchColor π (σ a) n j := by
    simp only [Schedule.ban,switched,switchColor,apply_ite σ,zero]
  simp only [← eq,Ne,EmbeddingLike.apply_eq_iff_eq,avoids]
  exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩

include use zero in
theorem upper_map (π : Orders K) (a : Fin 5) (n : ℕ) (u : ℝ) :
    ((palMix e).step (route I π) a (p v y) n).upper u i =
      CountScore.upper (rowF I σ i) π (σ a) n u := by
  have eq (j : ℕ) : (palMix e).read (avoids v ((route I π).ban a (p v y) j)) i =
      (CountScore.state (rowF I σ i) π (σ a) j : ℝ) / CountScore.total (rowF I σ i) := by
    apply read_map I σ e use
    intro x
    simp only [decide_eq_true_eq]
    exact switch_iff I σ zero π a j x
  have com : (palMix e).read (fun x => avoids v ((route I π).ban a (p v y) n) x ∧
      avoids v ((route I π).ban a (p v y) (n+1)) x) i =
      (CountScore.common (rowF I σ i) π (σ a) n : ℝ) / CountScore.total (rowF I σ i) := by
    apply read_map I σ e use
    intro x
    simp only [decide_eq_true_eq,switch_iff I σ zero,forall_and]
  simp only [StepData.upper,WordMix.step,CountScore.upper,com,eq]

theorem step_pos {W : Type} [Fintype W] (A : WordMix p q v W) (s : Schedule v)
    (a b : Fin 5) (n : ℕ) (u : ℝ) (t : W) :
    0 ≤ (A.step s a b n).upper u t := by
  let D := A.step s a b n
  have h : D.m t ≤ D.x t := by
    apply sum_le_sum
    intro x _
    split_ifs with h k
    · exact le_rfl
    · exact (k h.1).elim
    · exact A.pos x t
    exact le_rfl
  have hm : 0 ≤ D.m t := (A.step_eq s a b n).1 t
  have hh := mul_le_mul_of_nonneg_left (h.trans (le_max_left _ (D.y t))) (sq_nonneg u)
  change 0 ≤ D.upper u t
  rw [StepData.upper]
  have sq := sq_nonneg (1 - u*Real.sqrt (D.m t))
  rw [sub_sq,mul_pow,Real.sq_sqrt hm] at sq
  linarith only [hh,sq]

include use zero in
theorem price_map (a : Fin 5) (U : ℕ)
    (le : ∀ j : ↥(children v), degree (L.erase v.val) j.val ≤ 2)
    (hz : 0 < CountScore.total (rowF I σ i)) (ha : σ a ∉ missing K.mask) :
    (palMix e).price (uniformOrders K) (routes I) (U/100) a (p v y) i ≤
      CountScore.cost (rowF I σ i) U (σ a) := by
  apply le_trans _ (CountScore.avg_bound _ hz U _ ha)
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
  rw [← upper_map I σ e use zero i π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr ((le (I (π t))).trans (by simp [CaseKey.deg,K]))

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.price_map
