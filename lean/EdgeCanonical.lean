module
public import EdgeOrbit
@[expose] public section
namespace PC000657.Edge.FixedTable
open Finset
variable {c : CaseKey} {j : Pos c}

def column (T : FixedTable j) (a : Fin 5) :=
  ∑ i : Pos c, 32^i.val * (2 * iarm (T.masks i) a +
    if a ∈ colors (T.diag i) then 1 else 0)

theorem column_eq {T V : FixedTable j} {σ : Equiv.Perm (Fin 5)}
    (h : Relabel T V σ) (a : Fin 5) : V.column (σ a) = T.column a := by
  simp only [column,h.arm,h.diag]

def canonical (T : FixedTable j) : Bool :=
  (List.finRange 5).all fun a => (List.finRange 5).all fun b =>
    decide (a ∈ remaining c.mask → b ∈ remaining c.mask → a < b → T.column b ≤ T.column a)

def rankSum (T : FixedTable j) := ∑ a : Fin 5, a.val * T.column a

theorem sorted_pair {T V : FixedTable j} {a b : Fin 5} (ab : a < b)
    (h : Relabel T V (Equiv.swap a b)) (le : T.rankSum ≤ V.rankSum) :
    T.column b ≤ T.column a := by
  have rest : ∑ x ∈ (univ.erase a).erase b, x.val * V.column x =
      ∑ x ∈ (univ.erase a).erase b, x.val * T.column x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨xb,xa,_⟩ := mem_erase.mp hx |>.imp_right mem_erase.mp
    have e := column_eq h x
    rw [Equiv.swap_apply_of_ne_of_ne xa xb] at e
    rw [e]
  have expand (S : FixedTable j) : S.rankSum =
      (∑ x ∈ (univ.erase a).erase b, x.val * S.column x) +
      b.val * S.column b + a.val * S.column a := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨ab.ne',mem_univ b⟩),sum_erase_add _ _ (mem_univ a)]
    rfl
  have ea := column_eq h a
  have eb := column_eq h b
  rw [Equiv.swap_apply_left] at ea
  rw [Equiv.swap_apply_right] at eb
  rw [expand,expand,rest,ea,eb] at le
  by_contra! bad
  have lt : a.val < b.val := ab
  nlinarith

theorem canonical_complete (j : Pos c) (U : ℕ) (p : Panel) :
    (∀ T : FixedTable j, T.canonical = true → T.verify U p = true) ↔
    ∀ T : FixedTable j, T.verify U p = true := by
  classical
  refine ⟨fun test => ?_,fun h T _ => h T⟩
  intro W
  by_contra bad
  let S : Set (FixedTable j) := {T | T.verify U p ≠ true}
  let _ := finite_tables j
  obtain ⟨T,fail,small⟩ := Set.exists_min_image S rankSum (Set.toFinite _) ⟨W,bad⟩
  apply fail
  apply test
  simp only [canonical,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  intro a b ha hb ab
  simp only [remaining,mem_filter,other,mem_erase,mem_univ] at ha hb
  obtain ⟨V,h⟩ := rotate T (Equiv.swap a b)
    (Equiv.swap_apply_of_ne_of_ne ha.1.2.1.symm hb.1.2.1.symm)
    (Equiv.swap_apply_of_ne_of_ne ha.1.1.symm hb.1.1.symm)
    (fun x => swap_preserves _ a b x (iff_of_false ha.2 hb.2))
  exact sorted_pair ab h (small V (by change V.verify U p ≠ true; rw [h.test]; exact fail))

end PC000657.Edge.FixedTable
#print axioms PC000657.Edge.FixedTable.canonical_complete
