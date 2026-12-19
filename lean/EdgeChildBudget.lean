module
public import EdgePrivateRoute
public import EdgeChildFlexible
public import EdgeChildLink
@[expose] public section
namespace PC000657.Edge.Private.Child
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {g : Site v} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (hg : g ∈ own (I 0)) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (zero : σ (p v y) = 0) (i : Id p I g)


def rate (U : Fin 3 → ℕ) (o : Fin (Fintype.card (Orders K))) (j : ℕ) : ℝ :=
  if h : j < K.k then U ((Fintype.equivFin (Orders K)).symm o ⟨j,h⟩) / 100 else 0

include use zero in
theorem price_map (h l : ℕ) (a : Fin 5) (U : Fin 3 → ℕ)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Key h l).deg j)
    (hz : 0 < CountScore.total (F I σ i)) (ha : σ a ∉ missing K.mask) :
    Flexible.price (mix I hg e) (uniformOrders K) (routes I) (rate U) a (p v y) i ≤
      ChildScore.cost (c := Key h l) (F I σ i) U (σ a) := by
  apply le_trans _ (ChildScore.avg_bound (c := Key h l) _ hz U _ ha)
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
  erw [← Private.upper_map I hg σ e use zero i π a t.val,route_site]
  apply mul_le_mul_of_nonneg_right _ (step_pos _ _ _ _ _ _ _)
  exact Nat.cast_le.mpr (le (π t))

theorem private_budget (I : Ix v) (hg : g ∈ own (I 0))
    (h l : ℕ) (U : Fin 3 → ℕ) (panels : List Panel) (chain_ok : chain 0 panels = true)
    (tests : check (Key h l) U panels = true)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Key h l).deg j) :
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
  choose σ zero one sorted_ok using fun i : Id p I g =>
    rename_code I (index p (I 0) g i) ne
  let R := fun i : Id p I g => F I (σ i) i
  let C := fun i : Id p I g => ChildScore.cost (c := Key h l) (R i) U
  apply Flexible.budget e ne ord
  refine ⟨_,_,mix I hg e,uniformOrders K,routes I,fun a i => C i (σ i a),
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
  have test : verify (Key h l) (R i) U b = true :=
    packed_pass I _ hg _ (sorted_ok i) h l U panels tests b hb
  obtain ⟨hz,score⟩ := ChildScore.sound (c := Key h l) _ _ _ test
  refine ⟨fun a _ => ChildScore.cost_nonneg (c := Key h l) _ _ _,?_,?_,?_⟩
  · refine Eq.trans ?_ (mean_zero K (C i))
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  · intro z he
    specialize score z he
    simp only [Private.root_map I hg (σ i) e use,zero i,one i]
    apply le_trans _ score
    apply le_of_eq
    unfold ChildScore.endpoint Mix.score Mix.dual
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a _ good
  exact Child.price_map I hg (σ i) e use (zero i) i h l a U le hz ((use a).mp good)

end
end PC000657.Edge.Private.Child
#print axioms PC000657.Edge.Private.Child.private_budget
