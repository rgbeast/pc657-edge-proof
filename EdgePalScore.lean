module
public import EdgeCut
@[expose] public section
namespace PC000657.Edge.CountScore
open Finset
noncomputable section
variable {c : CaseKey}
abbrev Count (c : CaseKey) := (Pos c → Fin 5 → Bool) → ℕ
variable (F : Count c)

def mass (a : Fin 5) :=
  if a ∉ missing c.mask then F (fun _ x => decide (x ≠ a)) else 0
def total := ∑ a, mass F a
def root (a : Fin 5) : ℝ := (mass F a : ℝ) / total F
def state (π : Orders c) (a : Fin 5) (n : ℕ) :=
  F (fun i x => decide (x ≠ switchColor π a n i))
def common (π : Orders c) (a : Fin 5) (n : ℕ) :=
  F (fun i x => decide (x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i))
def upper (π : Orders c) (a : Fin 5) (n : ℕ) (u : ℝ) :=
  1-2*u*Real.sqrt ((common F π a n : ℝ) / total F) +
    u^2*max ((state F π a n : ℝ) / total F) ((state F π a (n+1) : ℝ) / total F)
def num (π : Orders c) (a : Fin 5) (n U : ℕ) :=
  Pair.numerator U (total F) (common F π a n) (state F π a n) (state F π a (n+1))
def bill (U : ℕ) (a : Fin 5) : ℤ :=
  if a ∉ missing c.mask then
    ((ceilDiv (∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℤ) * num F π a t.val U)
      (50 * (Fintype.card (Orders c) : ℤ))).toNat : ℤ) else 0
def cost (U : ℕ) (a : Fin 5) : ℝ := (bill F U a : ℝ)/(1000*total F)

theorem cost_nonneg (U : ℕ) (a : Fin 5) : 0 ≤ cost F U a := by
  unfold cost bill
  split <;> positivity

theorem upper_bound (hz : 0 < total F) (π : Orders c) (a : Fin 5) (n U : ℕ) :
    upper F π a n (U/100) ≤ (num F π a n U : ℝ)/(50000*total F) := by
  have hs := Nat.sqrt_le (1000^2*common F π a n*total F)
  have rt : ((Nat.sqrt (1000^2*common F π a n*total F) : ℕ) : ℝ)^2 ≤
      1000^2 * (common F π a n : ℝ) * total F := by
    rw [sq]; exact_mod_cast hs
  have z : 0 < (total F : ℝ) := by exact_mod_cast hz
  rw [upper,max_div_div_right z.le,num,Pair.numerator]
  push_cast
  exact Mix.roundStep _ _ _ _ _ z (Nat.cast_nonneg _) rt

theorem avg_bound (hz : 0 < total F) (U : ℕ) (a : Fin 5) (ha : a ∉ missing c.mask) :
    (∑ π : Orders c, (Fintype.card (Orders c) : ℝ)⁻¹ *
      ∑ t : Pos c, (c.deg (π t) : ℝ) * upper F π a t.val (U/100)) ≤ cost F U a := by
  have hn : (0 : ℤ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  rw [cost,bill,ite_eq_left ha,← ceil_nat _ _ (by positivity)]
  simp only [Int.cast_natCast]
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))
  push_cast
  rw [sum_div,sum_div]
  apply sum_le_sum
  intro π _
  rw [mul_sum,sum_div,sum_div]
  apply sum_le_sum
  intro t _
  have h : (0:ℝ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (upper_bound F hz π a t.val U) (Nat.cast_nonneg _))
    (by positivity)) ?_
  exact le_of_eq (by ring)

def endpoint (U : ℕ) (b : Panel) (z : ℝ) :=
  Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
    (root F 0) (root F 1) (cost F U 1) (meanRest c (cost F U))
    (fun a : Rest c => root F a.val - meanRest c (root F))
    (fun a : Rest c => cost F U a.val - meanRest c (cost F U)) z

theorem sound (U : ℕ) (b : Panel) (test : FixedTable.verifyUsing (c := c) F U b = true) :
    0 < total F ∧ ∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 → endpoint F U b z ≤ -1/125 := by
  change Pair.scoreRow c (mass F) (total F) (bill F U) b = true at test
  unfold Pair.scoreRow at test
  dsimp only at test
  obtain ⟨hw,hz,hm,hn,lo,hi⟩ := of_decide_eq_true test
  refine ⟨hz,?_⟩
  have ends (z : ℕ) (test : 125 * intScore (J := Rest c) (Fintype.card (Rest c)) 1000
      (total F) (mass F 0) (mass F 1)
      (∑ a : Rest c, (mass F a.val : ℤ)) (∑ a : Rest c, bill F U a.val)
      (bill F U 1) b.M b.V b.T b.B b.N b.hi z (fun a => mass F a.val) (fun a => bill F U a.val)
       ≤ -((Fintype.card (Rest c) : ℤ)*1000^3*total F)) :
      endpoint F U b (z/1000) ≤ -1/125 := by
    have h := intScore_sound (J := Rest c) (Fintype.card (Rest c)) 1000 (total F)
      (mass F 0) (mass F 1) (∑ a : Rest c, (mass F a.val : ℤ)) (∑ a : Rest c, bill F U a.val)
      (bill F U 1) b.M b.V b.T b.B b.N b.hi z (fun a => mass F a.val) (fun a => bill F U a.val)
      (by exact_mod_cast hw) (by decide) (by exact_mod_cast hz)
      (by exact_mod_cast hm) (by exact_mod_cast hn) test
    push_cast at h
    rw [FixedTable.mean_eq (c := c) (fun a => (mass F a : ℝ)),mul_assoc _ (1000:ℝ) (total F : ℝ),
      FixedTable.mean_eq (c := c) (fun a => (bill F U a : ℝ))] at h
    exact h
  rintro _ (rfl|rfl)
  · exact ends _ lo
  exact ends _ hi

end
end PC000657.Edge.CountScore
#print axioms PC000657.Edge.CountScore.avg_bound
#print axioms PC000657.Edge.CountScore.sound
