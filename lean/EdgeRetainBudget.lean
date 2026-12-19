module
public import EdgeRetainRoute
@[expose] public section
namespace PC000657.Edge.Retain
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem budget (I : Ix v) (D : Plan v) (star : Star (I 1))
    (h l U : ℕ) (panels : List Panel) (chain_ok : chain 0 panels = true)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y)
    (tests : ∀ r : Row D p (I 1), ∃ (σ : Perm) (T : Cut.Table K),
      σ (p v y) = 0 ∧ σ (q v y) = 1 ∧ Rep I D σ (c := K) r T ∧
      ∀ b ∈ panels, FixedTable.verifyUsing (c := Private.Key h l) (F T) U b = true)
    (le : ∀ j : Pos K, degree (L.erase v.val) (I j).val ≤ (Private.Key h l).deg j) :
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
  let C := fun i : Id D p I => CountScore.cost (c := Private.Key h l) (R i) U
  apply budget_of_rows e ne ord
  apply rows_of_words e
  refine ⟨_,_,mix I D star e,uniformOrders K,routes I,fun a i => C i (σ i a),
    fun i => meanRest K (CountScore.root (R i)),fun i => meanRest K (C i),
    b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,b.lo/1000,b.hi/1000,U/100,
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
  have test : FixedTable.verifyUsing (c := Private.Key h l) (R i) U b = true :=
    pass i b hb
  obtain ⟨hz,score⟩ := CountScore.sound (c := Private.Key h l) _ _ _ test
  refine ⟨fun a _ => CountScore.cost_nonneg (c := Private.Key h l) _ _ _,?_,?_,?_⟩
  · refine Eq.trans ?_ (mean_zero K (C i))
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  · intro z he
    specialize score z he
    simp only [Retain.root_map I D star (σ i) e use i (T i) (rep i),zero i,one i]
    apply le_trans _ score
    apply le_of_eq
    unfold CountScore.endpoint Mix.score Mix.dual
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a _ good
  exact Retain.price_map I D star (σ i) e use (zero i) i (T i) (rep i) h l a U le hz ((use a).mp good)

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.budget
