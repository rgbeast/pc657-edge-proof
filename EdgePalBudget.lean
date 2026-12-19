module
public import EdgePalRoute
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem pal_budget (U : ℕ) (panels : List Panel) (chain_ok : chain 0 panels = true)
    (tests : ∀ D : Pos K → PairSet, ∀ b ∈ panels,
      FixedTable.verifyUsing (c := K) (palCount D) U b = true)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (k : (children v).card = 3)
    (le : ∀ i : ↥(children v), degree (L.erase v.val) i.val ≤ 2) : Budget p q v y := by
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
  obtain ⟨σ,zero,one,bans⟩ := rename_mask (S := banned p v y.val) (T := missing K.mask)
    ne (by simp [ban]) (by decide) (by simp [ban,show (1 : Fin 5) ∉ missing K.mask by decide]) (by rw [ban]; decide)
  have use (a : Fin 5) : usable p q v a ↔ σ a ∉ missing K.mask :=
    (usable_iff e ne a).trans (not_congr (bans a).symm)
  have pal (a : Fin 5) : a ∈ palette p q v y ↔ σ a ∈ remaining K.mask := by
    simp only [palette,remaining,mem_filter,PC000657.Edge.other,mem_erase,mem_univ,use,
      ← zero,← one,Ne,EmbeddingLike.apply_eq_iff_eq]
  let τ : ↥(palette p q v y) ≃ Rest K := Equiv.subtypeEquiv σ pal
  let I : Ix v := (Fintype.equivFinOfCardEq (show Fintype.card ↥(children v) = 3 by simp [k])).symm
  let F := fun i : RowId p v => rowF I σ i
  apply budget_of_rows e ne ord
  apply rows_of_words e
  refine ⟨_,_,palMix e,uniformOrders K,routes I,fun a i => CountScore.cost (F i) U (σ a),
    fun i => meanRest K (CountScore.root (F i)),fun i => meanRest K (CountScore.cost (F i) U),
    b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,b.lo/1000,b.hi/1000,U/100,
    div_pos (by exact_mod_cast hm) (by norm_num),div_pos (by exact_mod_cast hn) (by norm_num),
    lower,upper,?_⟩
  intro i
  have test : FixedTable.verifyUsing (c := K) (F i) U b = true := tests _ b hb
  obtain ⟨hz,score⟩ := CountScore.sound _ _ _ test
  refine ⟨fun a _ => CountScore.cost_nonneg _ _ _,?_,?_,?_⟩
  · refine Eq.trans ?_ (mean_zero K (CountScore.cost (F i) U))
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  · intro z h
    specialize score z h
    simp only [root_map I σ e use,zero,one]
    apply le_trans _ score
    apply le_of_eq
    unfold CountScore.endpoint Mix.score Mix.dual
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a _ good
  exact price_map I σ e use zero i a U le hz ((use a).mp good)

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.pal_budget
