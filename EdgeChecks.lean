module
public import EdgeRounding
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {c : CaseKey} {j : Pos c}

theorem finite_tables (j : Pos c) : Finite (FixedTable j) := by
  let encode (T : FixedTable j) :=
    (T.diag,fun (i : Pos c) (t : Fin 3) => (T.masks i)[t.val]?)
  apply Finite.of_injective encode
  intro T U eq
  have diag : T.diag = U.diag := congrArg Prod.fst eq
  have masks : T.masks = U.masks := by
    funext i
    have h := (T.arm i).2.1
    apply List.ext_getElem (h.trans (U.arm i).2.1.symm)
    intro n ht hu
    have same := congrFun (congrFun (congrArg Prod.snd eq) i) (⟨n,by omega⟩ : Fin 3)
    change (T.masks i)[n]? = (U.masks i)[n]? at same
    rw [List.getElem?_eq_getElem ht,List.getElem?_eq_getElem hu] at same
    exact Option.some.inj same
  cases T
  cases U
  congr

abbrev Rest (c : CaseKey) := ↥(remaining c.mask)

def meanRest (c : CaseKey) (f : Fin 5 → ℝ) :=
  (∑ a : Rest c, f a.val) / (Fintype.card (Rest c) : ℝ)

theorem mean_zero (c : CaseKey) (f : Fin 5 → ℝ) :
    ∑ a : Rest c, (f a.val - meanRest c f) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,meanRest]
  by_cases h : Fintype.card (Rest c) = 0
  · have empty := Fintype.card_eq_zero_iff.mp h
    simp
  have ne : (Fintype.card (Rest c) : ℝ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

namespace FixedTable
variable (T : FixedTable j)

def cost (U : ℕ) (a : Fin 5) :=
  if a ∉ missing c.mask then (T.charge U a : ℝ) / (1000*T.total) else 0

def endpoint (U : ℕ) (b : Panel) (z : ℕ) :=
  Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
    (T.root 0) (T.root 1) (T.cost U 1) (meanRest c (T.cost U))
    (fun a : Rest c => T.root a.val - meanRest c T.root)
    (fun a : Rest c => T.cost U a.val - meanRest c (T.cost U)) (z/1000)

def passes (U : ℕ) (b : Panel) : Prop :=
  0 < T.total ∧ T.endpoint U b b.lo ≤ -1/125 ∧ T.endpoint U b b.hi ≤ -1/125

end FixedTable

def FiniteChecks (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, T.passes e.U b

theorem fixed_of_checks {e : Entry} {b : Panel} (h : FiniteChecks e b) : FixedBound e b := by
  intro j hj T
  obtain ⟨hz,left,right⟩ := h j hj T
  refine ⟨T.cost e.U,meanRest e.key T.root,meanRest e.key (T.cost e.U),?_,
    mean_zero _ _,?_,?_⟩
  · intro a _
    unfold FixedTable.cost
    split
    · positivity
    exact le_rfl
  · intro z he
    rcases he with rfl|rfl
    · exact left
    exact right
  intro a _ good
  rw [FixedTable.cost,ite_eq_left good]
  exact T.charge_bound hz a e.U

theorem joint_of_checks (tests : ∀ e ∈ book, ∀ b ∈ e.panels, FiniteChecks e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_fixed fun e he b hb => fixed_of_checks (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.finite_tables
#print axioms PC000657.Edge.joint_of_checks
