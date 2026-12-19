module
public import EdgeCenterLayout
public import EdgeWingTest
public import EdgePrivate321
public import EdgeSingleLayout
public import EdgeSharedLayout
public import EdgeAnalytic
public import EdgeAMBound
public import EdgePalLink
public import EdgeChildLayout
public import EdgeCut
@[expose] public section
namespace PC000657.Edge.Refined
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

instance (c : CaseKey) : Decidable (Shared.Covered c) := by
  unfold Shared.Covered
  infer_instance

def hard (c : CaseKey) := decide (3 ≤ max c.d (max c.h c.l) ∧ ¬ Private.Child.Covered c ∧ ¬ Shared.Covered c ∧ c ≠ OneDiag.target ∧ c ≠ Center.target)

theorem counts_dense (p321 : Private.Child.Test 2 1) (diag : Shared.Test) (single : OneDiag.Test) (center : Center.Test)
    (tests : ∀ a ∈ book, (a.key.k = 3 → hard a.key = true) →
    CaseBound a.key) : CountBound := by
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
    by_cases both : Shared.Covered a.key
    · exact Shared.use_layout diag e ord ne fit.1 both
    by_cases one : a.key = OneDiag.target
    · exact OneDiag.use_layout single e ord ne (one ▸ fit.1)
    by_cases central : a.key = Center.target
    · exact Center.use_layout center e ord ne (central ▸ fit.1)
    have cert : CaseBound a.key := tests a ha (by
      intro hk
      exact decide_eq_true ⟨by omega,(fun h => covered ⟨hk,h⟩),both,one,central⟩)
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

def panels2 := (book[10]'(by decide)).panels
def panels3 := (book[11]'(by decide)).panels

theorem last_two : denseTriples =
    [⟨Wing.K 2,170,panels2⟩,⟨Wing.K 3,170,panels3⟩] := by rfl

def WingChecks : Prop :=
  Wing.check 2 170 panels2 Pool.pool10 = true ∧ Wing.check 3 170 panels3 Pool.pool11 = true

theorem joint_cases (p321 : Private.Child.Test 2 1) (diag : Shared.Test) (single : OneDiag.Test) (center : Center.Test)
    (two : checkArity 2 = true) (left : CaseBound (Wing.K 2)) (right : CaseBound (Wing.K 3)) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_counts
  apply counts_dense p321 diag single center
  intro a ha big
  have ht : book.all (fun t => decide (t.key.k = 1 ∨ t.key.k = 2 ∨ t.key.k = 3)) = true :=
    by decide +kernel
  have h : a.key.k = 1 ∨ a.key.k = 2 ∨ a.key.k = 3 :=
    of_decide_eq_true (List.all_eq_true.mp ht a ha)
  rcases h with h|h|h
  · intro L; exact case_of_entry a ha (singles_verified a ha h)
  · intro L; exact case_of_entry a ha ((checkArity_spec _).mp two a ha h)
  have hm : a ∈ denseTriples := List.mem_filter.mpr ⟨ha,by rw [Bool.and_eq_true]; exact ⟨by simp [h],big h⟩⟩
  rw [last_two,List.mem_cons,List.mem_singleton] at hm
  rcases hm with rfl|rfl
  · intro L; exact left
  intro L; exact right

theorem from_wing2 (ok : Wing.check 2 170 panels2 Pool.pool10 = true) : CaseBound (Wing.K 2) :=
  case_of_entry ⟨Wing.K 2,170,panels2⟩ (by
    change book[10]'(by decide) ∈ book
    exact List.getElem_mem _)
    (Wing.sound (h := 2) 170 panels2 Pool.pool10 Pool.covers10 ok)

theorem from_wing3 (ok : Wing.check 3 170 panels3 Pool.pool11 = true) : CaseBound (Wing.K 3) :=
  case_of_entry ⟨Wing.K 3,170,panels3⟩ (by
    change book[11]'(by decide) ∈ book
    exact List.getElem_mem _)
    (Wing.sound (h := 3) 170 panels3 Pool.pool11 Pool.covers11 ok)

theorem joint_dense (p321 : Private.Child.Test 2 1) (diag : Shared.Test) (single : OneDiag.Test) (center : Center.Test)
    (two : checkArity 2 = true) (three : WingChecks) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_cases p321 diag single center two (from_wing2 three.1) (from_wing3 three.2)

theorem remaining : denseTriples.length = 2 := by decide +kernel

theorem joint_pending (diag : Shared.Test) (single : OneDiag.Test) (center : Center.Test)
    (three : WingChecks) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_dense ⟨_,_,Private.Child.C321.covered,Private.Child.C321.verified⟩ diag single center pairs_complete three

end
end PC000657.Edge.Refined
#print axioms PC000657.Edge.Refined.joint_pending
