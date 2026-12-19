module
public import EdgePalTest
public import EdgePalBudget
@[expose] public section
namespace PC000657.Edge.PalTest
open Finset Fiber
open scoped Classical

theorem represent (D : Pos K → PairSet) :
    ∃ x ∈ masks, ∃ y ∈ masks, ∃ z ∈ masks, palCount D = (table x y z).count := by
  let m := fun i => maskOf (Equiv.refl _) (D i).val
  have ok (i) : m i ∈ masks := (masks_ok _).mpr ((mask_size _ _).trans (D i).property)
  refine ⟨m 0,ok _,m 1,ok _,m 2,ok _,?_⟩
  let T := table (m 0) (m 1) (m 2)
  have w (i : Pos K) (a : Fin 5) : T.weight i a = if a ∈ (D i).val then 1 else 0 := by
    have me : a ∈ colors (m i) ↔ a ∈ (D i).val := colors_mem (Equiv.refl _) _ a
    have eq : ![m 0,m 1,m 2] i = m i := by change Fin 3 at i; fin_cases i <;> rfl
    simp only [colors,missing,mem_filter,mem_univ,true_and] at me
    simp only [T,table,eq,me]
  funext B
  let f := fun i => ∑ a, if B i a then (if a ∈ (D i).val then 1 else 0 : ℕ) else 0
  change (∏ i, f i) = T.count B
  rw [← mul_prod_erase _ f (mem_univ (1 : Fin 3)),sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [w,show T.diag = fun _ => 0 from rfl,FixedTable.message,ite_true]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl ?_)
  intro i _
  exact sum_congr rfl fun x _ => by rw [w]

theorem universal (D : Pos K → PairSet) (b : Panel) (hb : b ∈ panels) :
    FixedTable.verifyUsing (c := K) (palCount D) U b = true := by
  obtain ⟨x,hx,y,hy,z,hz,eq⟩ := represent D
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp all_ok x hx) y hy) z hz
  have h' := List.all_eq_true.mp h b hb
  rw [Cut.stats_eq (c := key) (table x y z) U] at h'
  rw [eq]
  exact h'

theorem triple_budget {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (k : (children v).card = 3)
    (le : ∀ i : ↥(children v), degree (L.erase v.val) i.val ≤ 2) : Budget p q v y :=
  pal_budget U panels chain_ok universal e ord ne k le

end PC000657.Edge.PalTest
#print axioms PC000657.Edge.PalTest.triple_budget
