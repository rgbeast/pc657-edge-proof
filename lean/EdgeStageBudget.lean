module
public import EdgeRetainRoute
public import EdgeChildFlexible
public import EdgeStageLink
@[expose] public section
namespace PC000657.Edge.Timed
open Finset Fiber Retain
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (R : Plan v) (star : Star (I 1)) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : Id R p I) (T : Cut.Table K) (hT : Rep I R σ (c := K) (index R p (I 1) i) T)

abbrev Bound (d h l : ℕ) : CaseKey := ⟨3,0,0,0,d,h,l⟩

def rate (U : Rates) (o : Fin (Fintype.card (Orders K))) (j : ℕ) : ℝ :=
  if h : j < K.k then U ((Fintype.equivFin (Orders K)).symm o ⟨j,h⟩) j / 100 else 0

include use zero hT in
theorem price_map (d h l : ℕ) (a : Fin 5) (U : Rates)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Bound d h l).deg j)
    (hz : 0 < CountScore.total (F T)) (ha : σ a ∉ missing K.mask) :
    Flexible.price (mix I R star e) (uniformOrders K) (routes I) (rate U) a (p v y) i ≤
      StageScore.cost (c := Bound d h l) (F T) U (σ a) := by
  apply le_trans _ (StageScore.avg_bound (c := Bound d h l) _ hz U _ ha)
  unfold Flexible.price Mix.E
  rw [← Equiv.sum_comp (Fintype.equivFin (Orders K))]
  apply sum_le_sum
  intro π _
  simp only [uniformOrders,routes,Equiv.symm_apply_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ j ∈ range K.k, _) ≤ _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro t _
  simp only [rate,Equiv.symm_apply_apply,dite_eq_left t.isLt]
  erw [← Retain.upper_map I R star σ e use zero i T hT π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr (le (π t))

theorem budget (I : Ix v) (D : Plan v) (star : Star (I 1))
    (d h l : ℕ) (U : Rates) (panels : List Panel) (chain_ok : chain 0 panels = true)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y)
    (tests : ∀ r : Row D p (I 1), ∃ (σ : Perm) (T : Cut.Table K),
      σ (p v y) = 0 ∧ σ (q v y) = 1 ∧ Rep I D σ (c := K) r T ∧
      ∀ b ∈ panels, verify (Bound d h l) (F T) U b = true)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Bound d h l).deg j) :
    Budget p q v y := by
  have k : (children v).card = 3 := by
    simpa [Pos,K] using (Fintype.card_congr I).symm
  have hb := cavity_lt e.flip
  rw [cavity_symm q p] at hb
  have den := sub_pos.mpr hb
  have lo : 0 ≤ imbalance p q v y :=
    div_nonneg (sub_nonneg.mpr (cavity_order e ord)) den.le
  have hi : imbalance p q v y ≤ 1 :=
    (div_le_one den).mpr (sub_le_sub_right (cavity_lt e).le _)
  obtain ⟨b,hb,hm,hn,lower,upper⟩ := chain_cover chain_ok (by decide)
    (r := imbalance p q v y) (by simpa using lo) hi
  have empty : slots v y.val = ∅ := card_eq_zero.mp (by have := slot_count v y e.1; omega)
  have ban : banned p v y.val = ∅ := by simp [banned,empty]
  choose σ T zero one rep pass using fun i : Id D p I =>
    tests (index D p (I 1) i)
  let R := fun i : Id D p I => F (T i)
  let C := fun i : Id D p I => StageScore.cost (c := Bound d h l) (R i) U
  apply Flexible.budget e ne ord
  refine ⟨_,_,mix I D star e,uniformOrders K,routes I,fun a i => C i (σ i a),
    fun i => meanRest K (CountScore.root (R i)),fun i => meanRest K (C i),
    b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,b.lo/1000,b.hi/1000,rate U,
    div_pos (by exact_mod_cast hm) (by norm_num),div_pos (by exact_mod_cast hn) (by norm_num),
    lower,upper,?_⟩
  intro i
  have use (a : Fin 5) : usable p q v a ↔ σ i a ∉ missing K.mask := by
    rw [usable_iff e ne,ban]
    simp [show missing K.mask = ∅ by decide]
  have pal (a : Fin 5) : a ∈ palette p q v y ↔ σ i a ∈ remaining K.mask := by
    simp only [palette,remaining,mem_filter,PC000657.Edge.other,mem_erase,mem_univ,use,
      ← zero i,← one i,Ne,EmbeddingLike.apply_eq_iff_eq]
  let τ : ↥(palette p q v y) ≃ Rest K := Equiv.subtypeEquiv (σ i) pal
  have test : verify (Bound d h l) (R i) U b = true :=
    pass i b hb
  obtain ⟨hz,score⟩ := StageScore.sound (c := Bound d h l) _ _ _ test
  refine ⟨fun a _ => StageScore.cost_nonneg (c := Bound d h l) _ _ _,?_,?_,?_⟩
  · refine Eq.trans ?_ (mean_zero K (C i))
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  · intro z he
    specialize score z he
    simp only [Retain.root_map I D star (σ i) e use i (T i) (rep i),zero i,one i]
    apply le_trans _ score
    apply le_of_eq
    unfold StageScore.endpoint Mix.score Mix.dual
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a _ good
  exact Timed.price_map I D star (σ i) e use (zero i) i (T i) (rep i) d h l a U le hz ((use a).mp good)

end
end PC000657.Edge.Timed
#print axioms PC000657.Edge.Timed.budget
