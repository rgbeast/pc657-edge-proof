module
public import EdgeAMBound
public import EdgePalLink
public import EdgeChildLayout
public import EdgeCut
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey}

def branches (c : CaseKey) := c.d + c.h + c.l

theorem layout_branches (h : Layout v c) : outgoing v = branches c := by
  rw [outgoing,← sum_attach]
  cases h with
  | single m i cover => rw [cover,sum_singleton]; rfl
  | pair m i j ne cover => rw [cover,sum_pair ne]; rfl
  | triple i j k ij ik jk cover _ =>
    rw [cover,sum_insert (by simp [ij,ik]),sum_pair jk]
    simp [branches,branch,add_assoc]

theorem case_of_entry (e : Entry) (he : e ∈ book)
    (pass : ∀ b ∈ e.panels, IntegerChecks e b) : CaseBound e.key := by
  have ok := List.all_eq_true.mp book_valid e he
  have chain_ok := (Bool.and_eq_true _ _ |>.mp ok).2
  intro L v y p q edge fit r lo hi
  obtain ⟨b,hb,hm,hn,lower,upper⟩ := chain_cover chain_ok (by decide)
    (r := r) (by simpa using lo) hi
  have tests : FiniteChecks e b :=
    fun j hj T => T.verify_sound _ _ (pass b hb j hj T)
  have witness : WitnessRows e b := witness_of_tables (tables_of_fixed (fixed_of_checks tests))
  obtain ⟨o,ν,orders,rows⟩ := witness v y p q edge fit
  refine ⟨o,ν,orders,b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,
    b.lo/1000,b.hi/1000,e.U/100,?_,?_,lower,upper,rows⟩
  · exact div_pos (by exact_mod_cast hm) (by norm_num)
  · exact div_pos (by exact_mod_cast hn) (by norm_num)

theorem three_layout {a : Entry} (fit : Layout v a.key)
    (hk : a.key.k = 3) (lim : a.key.d ≤ 2 ∧ a.key.h ≤ 2 ∧ a.key.l ≤ 2) :
    (children v).card = 3 ∧ ∀ i : Fiber.KidAt v, Fiber.deg i ≤ 2 := by
  generalize a.key = t at fit hk lim
  cases fit with
  | single => change 1 = 3 at hk; omega
  | pair => change 2 = 3 at hk; omega
  | triple i j k ij ik jk cover _ =>
    constructor
    · rw [← card_attach,cover]
      simp [ij,ik,jk]
    intro x
    have h : x ∈ (children v).attach := mem_attach _ _
    rw [cover] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact lim.1
    · exact lim.2.1
    · exact lim.2.2

instance (c : CaseKey) : Decidable (Private.Child.Covered c) := by
  unfold Private.Child.Covered
  infer_instance

def hard (c : CaseKey) := decide (3 ≤ max c.d (max c.h c.l) ∧ ¬ Private.Child.Covered c)

theorem counts_dense (p321 : Private.Child.Test 2 1)
    (tests : ∀ a ∈ book, (a.key.k = 3 → hard a.key = true) →
    ∀ b ∈ a.panels, IntegerChecks a b) : CountBound := by
  intro L v y p q e ord
  by_cases small : outgoing v ≤ 2
  · exact sparse_budget e ord small
  by_cases same : configurations q ⊆ configurations p
  · exact same_budget p q v y (eq_of_subset_of_card_le same ord).symm
  obtain ⟨σ,hq,hp⟩ := not_subset.mp same
  have eq : σ v = p v y := by
    by_contra no
    exact hp (transfer e σ hq no)
  have ne : p v y ≠ q v y := by
    rw [← eq]
    exact (show valid q σ from (mem_filter.mp hq).2).2 v y e.1
  by_cases pinned : (children v).card = 3 ∧
      ∀ i : Fiber.KidAt v, ¬ pinOK p v (Fiber.child i) (p v y)
  · obtain ⟨k,pin⟩ := pinned
    exact Fiber.am_budget e ord ne k pin
  have ok : usable p q v (p v y) := Or.inr (by
    rw [← eq]; exact (show valid q σ from (mem_filter.mp hq).2).2 v)
  by_cases active : ∃ x ∈ children v, 0 < degree (L.erase v.val) x
  · obtain ⟨c,hc,fit⟩ := case_coverage e ne ok active
    rw [← book_keys] at hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    by_cases thin : a.key.k = 3 ∧ a.key.d ≤ 2 ∧ a.key.h ≤ 2 ∧ a.key.l ≤ 2
    · obtain ⟨k,le⟩ := three_layout (a := a) fit.1 thin.1 thin.2
      by_cases d : outgoing v = 3
      · have allow : allowed q v (p v y) := by
          rw [← eq]; exact (show valid q σ from (mem_filter.mp hq).2).2 v
        exact Fiber.three_budget e ord ne allow k le d
      exact PalTest.triple_budget e ord ne k le
    by_cases covered : a.key.k = 3 ∧ Private.Child.Covered a.key
    · exact Private.Child.use_layout p321 e ord ne fit.1 covered.1 covered.2
    have cert : CaseBound a.key := case_of_entry a ha (tests a ha (by
      intro hk
      exact decide_eq_true ⟨by omega,fun h => covered ⟨hk,h⟩⟩))
    have hb := cavity_lt e.flip
    rw [cavity_symm q p] at hb
    have den := sub_pos.mpr hb
    apply budget_of_rows e ne ord
    apply rows_of_words e
    apply words_of_local e
    apply cert v y p q e fit
    · exact div_nonneg (sub_nonneg.mpr (cavity_order e ord)) den.le
    exact (div_le_one den).mpr (sub_le_sub_right (cavity_lt e).le _)
  exact leaf_budget p q v y fun x hx => Nat.eq_zero_of_not_pos fun h => active ⟨x,hx,h⟩

def denseTriples := book.filter fun a => a.key.k == 3 && hard a.key

theorem joint_dense (p321 : Private.Child.Test 2 1)
    (two : checkArity 2 = true) (three : denseTriples.all Cut.entry = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_counts
  apply counts_dense p321
  intro a ha big
  have ht : book.all (fun t => decide (t.key.k = 1 ∨ t.key.k = 2 ∨ t.key.k = 3)) = true :=
    by decide +kernel
  have h : a.key.k = 1 ∨ a.key.k = 2 ∨ a.key.k = 3 :=
    of_decide_eq_true (List.all_eq_true.mp ht a ha)
  rcases h with h|h|h
  · exact singles_verified a ha h
  · exact (checkArity_spec _).mp two a ha h
  have hm : a ∈ denseTriples := List.mem_filter.mpr ⟨ha,by rw [Bool.and_eq_true]; exact ⟨by simp [h],big h⟩⟩
  have test := List.all_eq_true.mp three a hm
  rw [Cut.entry_eq] at test
  exact Cube.entry_sound a h test

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_dense
