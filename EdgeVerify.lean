module
public import EdgeIntScore
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
variable {c : CaseKey} {j : Pos c}

namespace FixedTable
variable (T : FixedTable j)

def icost (U : ℕ) (a : Fin 5) : ℤ :=
  if a ∉ missing c.mask then T.icharge U a else 0

def value (U : ℕ) (b : Panel) (z : ℕ) : ℤ :=
  let X := fun a : Rest c => (T.imass a.val : ℤ)
  let Y := fun a : Rest c => T.icost U a.val
  intScore (Fintype.card (Rest c)) 1000 T.itotal (T.imass 0) (T.imass 1)
    (∑ a, X a) (∑ a, Y a) (T.icost U 1) b.M b.V b.T b.B b.N b.hi z X Y

def limit : ℤ := -((Fintype.card (Rest c) : ℤ)*1000^3*T.itotal)

theorem cost_eq (U : ℕ) (a : Fin 5) : (T.icost U a : ℝ) / (1000*T.total) = T.cost U a := by
  unfold icost cost
  split <;> simp [icharge_eq]

theorem mean_eq (f : Fin 5 → ℝ) (D : ℝ) :
    (∑ a : Rest c, f a.val) / ((Fintype.card (Rest c) : ℝ) * D) =
      meanRest c (fun a => f a / D) := by
  rw [meanRest,← sum_div]
  ring

set_option maxHeartbeats 800000 in
theorem endpoint_ok (U : ℕ) (b : Panel) (z : ℕ)
    (hw : 0 < Fintype.card (Rest c)) (hz : 0 < T.itotal)
    (hm : 0 < b.M) (hn : 0 < b.N)
    (test : 125 * T.value U b z ≤ T.limit) : T.endpoint U b z ≤ -1/125 := by
  have h := intScore_sound (J := Rest c) (Fintype.card (Rest c)) 1000 T.itotal
    (T.imass 0) (T.imass 1)
    (∑ a : Rest c, (T.imass a.val : ℤ)) (∑ a : Rest c, T.icost U a.val) (T.icost U 1)
    b.M b.V b.T b.B b.N b.hi z (fun a => T.imass a.val) (fun a => T.icost U a.val)
    (by exact_mod_cast hw) (by decide) (by exact_mod_cast hz)
    (by exact_mod_cast hm) (by exact_mod_cast hn) test
  push_cast at h
  simp only [cast_itotal,cast_imass] at h
  have pc : (∑ a : Rest c, (T.icost U a.val : ℝ)) /
      ((Fintype.card (Rest c) : ℝ)*1000*T.total) = meanRest c (T.cost U) := by
    rw [mul_assoc,mean_eq (c := c) (fun a => (T.icost U a : ℝ))]
    simp only [T.cost_eq]
  rw [mean_eq (c := c) T.mass,pc] at h
  simp only [cost_eq] at h
  exact h

def verify (U : ℕ) (b : Panel) : Bool :=
  decide (0 < Fintype.card (Rest c) ∧ 0 < T.itotal ∧ 0 < b.M ∧ 0 < b.N ∧
    125 * T.value U b b.lo ≤ T.limit ∧ 125 * T.value U b b.hi ≤ T.limit)

theorem verify_sound (U : ℕ) (b : Panel) (h : T.verify U b = true) : T.passes U b := by
  obtain ⟨hw,hz,hm,hn,left,right⟩ := of_decide_eq_true h
  refine ⟨?_,T.endpoint_ok U b _ hw hz hm hn left,T.endpoint_ok U b _ hw hz hm hn right⟩
  rw [← T.cast_itotal]
  exact_mod_cast hz

end FixedTable

def IntegerChecks (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, T.verify e.U b = true

theorem joint_of_integer (tests : ∀ e ∈ book, ∀ b ∈ e.panels, IntegerChecks e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_checks fun e he b hb j hj T => T.verify_sound _ _ (tests e he b hb j hj T)

end PC000657.Edge
#print axioms PC000657.Edge.FixedTable.verify_sound
#print axioms PC000657.Edge.joint_of_integer
