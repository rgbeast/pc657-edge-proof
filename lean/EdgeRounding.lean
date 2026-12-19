module
public import EdgeFinite
@[expose] public section
namespace PC000657.Edge.FixedTable
open Finset
open scoped Classical
noncomputable section
variable {c : CaseKey} {j : Pos c} (T : FixedTable j)

def commonMass (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.count (fun i x => x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i)

def switchMass (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.count (fun i x => x ≠ switchColor π a n i)

def numerator (π : Orders c) (a : Fin 5) (n : ℕ) (U : ℕ) : ℝ :=
  let s := ⌊Real.sqrt (1000^2 * T.commonMass π a n * T.total)⌋₊
  50000*T.total - U*(s : ℝ) + 5*(U : ℝ)^2*max (T.switchMass π a n) (T.switchMass π a (n+1))

theorem count_nonneg (B : Pos c → Fin 5 → Prop) : 0 ≤ T.count B := by
  have code (ms : List (Fin 32)) (a : Fin 5) : 0 ≤ codeWeight ms a := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.cast_nonneg _
  apply sum_nonneg
  intro b _
  apply mul_nonneg (ite_nonneg (code _ _) le_rfl)
  apply prod_nonneg
  intro i _
  exact sum_nonneg fun a _ => ite_nonneg
    (mul_nonneg (code _ _) (ite_nonneg zero_le_one (Nat.cast_nonneg _))) le_rfl

theorem step_bound (hz : 0 < T.total) (π : Orders c) (a : Fin 5) (n : ℕ) (U : ℕ) :
    T.step π a n (U/100) ≤ T.numerator π a n U / (50000*T.total) := by
  have hq : 0 ≤ T.commonMass π a n := T.count_nonneg _
  have h : 0 ≤ 1000^2 * T.commonMass π a n * T.total := by positivity
  simp only [step,max_div_div_right hz.le,numerator]
  apply Mix.roundStep _ _ _ _ _ hz (Nat.cast_nonneg _)
  exact ((sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mpr
    (Nat.floor_le (Real.sqrt_nonneg _))).trans_eq (Real.sq_sqrt h)

def charge (U : ℕ) (a : Fin 5) :=
  ⌈(∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℝ) * T.numerator π a t.val U) /
    (50 * (Fintype.card (Orders c) : ℝ))⌉₊

theorem charge_bound (hz : 0 < T.total) (a : Fin 5) (U : ℕ) :
    T.average (U/100) a ≤ T.charge U a / (1000*T.total) := by
  have hn : (0 : ℝ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [sum_div,sum_div]
  apply sum_le_sum
  intro π _
  rw [mul_sum,sum_div,sum_div]
  apply sum_le_sum
  intro t _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (T.step_bound hz π a t.val U) (Nat.cast_nonneg _))
    (by positivity)) ?_
  exact le_of_eq (by ring)

end
end PC000657.Edge.FixedTable
#print axioms PC000657.Edge.FixedTable.charge_bound
