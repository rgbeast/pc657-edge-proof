module
public import EdgeChildTest
@[expose] public section
namespace PC000657.Edge.StageScore
open Finset CountScore
noncomputable section
variable {c : CaseKey} (F : Count c)

def bill (U : Pos c → ℕ → ℕ) (a : Fin 5) : ℤ :=
  if a ∉ missing c.mask then
    ((ceilDiv (∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℤ) * num F π a t.val (U (π t) t.val))
      (50 * (Fintype.card (Orders c) : ℤ))).toNat : ℤ) else 0
def cost (U : Pos c → ℕ → ℕ) (a : Fin 5) : ℝ := (bill F U a : ℝ)/(1000*CountScore.total F)

theorem cost_nonneg (U : Pos c → ℕ → ℕ) (a : Fin 5) : 0 ≤ cost F U a := by
  unfold cost bill
  split <;> positivity

theorem avg_bound (hz : 0 < CountScore.total F) (U : Pos c → ℕ → ℕ) (a : Fin 5) (ha : a ∉ missing c.mask) :
    (∑ π : Orders c, (Fintype.card (Orders c) : ℝ)⁻¹ *
      ∑ t : Pos c, (c.deg (π t) : ℝ) * upper F π a t.val (U (π t) t.val/100)) ≤ cost F U a := by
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
    (mul_le_mul_of_nonneg_left (upper_bound F hz π a t.val (U (π t) t.val)) (Nat.cast_nonneg _))
    (by positivity)) ?_
  exact le_of_eq (by ring)

def endpoint (U : Pos c → ℕ → ℕ) (b : Panel) (z : ℝ) :=
  Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
    (root F 0) (root F 1) (cost F U 1) (meanRest c (cost F U))
    (fun a : Rest c => root F a.val - meanRest c (root F))
    (fun a : Rest c => cost F U a.val - meanRest c (cost F U)) z

theorem sound (U : Pos c → ℕ → ℕ) (b : Panel) (test : Pair.scoreRow c (mass F) (CountScore.total F) (bill F U) b = true) :
    0 < CountScore.total F ∧ ∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 → endpoint F U b z ≤ -1/125 := by
  change Pair.scoreRow c (mass F) (CountScore.total F) (bill F U) b = true at test
  unfold Pair.scoreRow at test
  dsimp only at test
  obtain ⟨hw,hz,hm,hn,lo,hi⟩ := of_decide_eq_true test
  refine ⟨hz,?_⟩
  have ends (z : ℕ) (test : 125 * intScore (J := Rest c) (Fintype.card (Rest c)) 1000
      (CountScore.total F) (mass F 0) (mass F 1)
      (∑ a : Rest c, (mass F a.val : ℤ)) (∑ a : Rest c, bill F U a.val)
      (bill F U 1) b.M b.V b.T b.B b.N b.hi z (fun a => mass F a.val) (fun a => bill F U a.val)
       ≤ -((Fintype.card (Rest c) : ℤ)*1000^3*CountScore.total F)) :
      endpoint F U b (z/1000) ≤ -1/125 := by
    have h := intScore_sound (J := Rest c) (Fintype.card (Rest c)) 1000 (CountScore.total F)
      (mass F 0) (mass F 1) (∑ a : Rest c, (mass F a.val : ℤ)) (∑ a : Rest c, bill F U a.val)
      (bill F U 1) b.M b.V b.T b.B b.N b.hi z (fun a => mass F a.val) (fun a => bill F U a.val)
      (by exact_mod_cast hw) (by decide) (by exact_mod_cast hz)
      (by exact_mod_cast hm) (by exact_mod_cast hn) test
    push_cast at h
    rw [FixedTable.mean_eq (c := c) (fun a => (mass F a : ℝ)),mul_assoc _ (1000:ℝ) (CountScore.total F : ℝ),
      FixedTable.mean_eq (c := c) (fun a => (bill F U a : ℝ))] at h
    exact h
  rintro _ (rfl|rfl)
  · exact ends _ lo
  exact ends _ hi

end
end PC000657.Edge.StageScore
#print axioms PC000657.Edge.StageScore.sound
#print axioms PC000657.Edge.StageScore.avg_bound
