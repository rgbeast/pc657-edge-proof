module
public import EdgeSharedTest
@[expose] public section
namespace PC000657.Edge.Shared
open Finset
noncomputable section
abbrev K₂ : CaseKey := ⟨3,0,1,1,2,2,3⟩
abbrev K₃ : CaseKey := ⟨3,0,1,1,1,3,3⟩

variable (T : Cut.Table K)
def bill (U : ℕ) (a : Fin 5) : ℤ :=
  ((ceilDiv (chargeMax T U (CountScore.total (c := K) T.count) a) 300).toNat : ℤ)
def cost (U : ℕ) (a : Fin 5) : ℝ :=
  (bill T U a : ℝ)/(1000*CountScore.total (c := K) T.count)

theorem cost_nonneg (U : ℕ) (a : Fin 5) : 0 ≤ cost T U a := by
  unfold cost bill
  positivity

theorem stats_eq (U : ℕ) :
    (stats T U).good = Pair.scoreRow K (CountScore.mass (c := K) T.count)
      (CountScore.total (c := K) T.count) (bill T U) := by
  have h : Cut.mass (c := K) T = CountScore.mass (c := K) T.count := by
    funext a
    have e := Cut.single_eq (c := K) T (fun _ => a)
    simp only [Cut.mass,CountScore.mass,e]
  simp only [stats,Moments.good_eq,Cut.sum5_eq,h]
  rfl

theorem fee_eq (d : CaseKey) (F : Cube.Counts) (U : ℕ) (a : Fin 5)
    (ha : a ∉ missing (Cube.key d).mask) :
    CountScore.bill (c := Cube.key d) F U a =
      ((ceilDiv (Cube.edges (Cube.charge d F U (CountScore.total (c := Cube.key d) F) a))
        300).toNat : ℤ) := by
  have size : (50 * (Fintype.card (Orders (Cube.key d)) : ℤ)) = 300 := by
    change (50 * (Fintype.card Cube.P : ℤ)) = 300
    decide +kernel
  rw [CountScore.bill,ite_eq_left ha,size,← Cube.schedules_eq]
  rfl

theorem round_le (x y : ℤ) (h : x ≤ y) :
    ((ceilDiv x 300).toNat : ℤ) ≤ ((ceilDiv y 300).toNat : ℤ) := by
  unfold ceilDiv
  omega

theorem dominates (d : CaseKey) (ok : d = K ∨ d = K₂ ∨ d = K₃)
    (U : ℕ) (a : Fin 5) :
    CountScore.cost (c := Cube.key d) T.count U a ≤ cost T U a := by
  have le (Z : ℕ) : Cube.edges (Cut.price3 (c := d) (rekey d T) U Z a) ≤ chargeMax T U Z a := by
    unfold chargeMax
    rcases ok with rfl|rfl|rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have m : d.mask = 0 := by rcases ok with rfl|rfl|rfl <;> rfl
  have mass : CountScore.total (c := Cube.key d) T.count = CountScore.total (c := K) T.count := by
    simp only [CountScore.total,CountScore.mass,Cube.key,m]
  have ha : a ∉ missing (Cube.key d).mask := by
    change a ∉ missing d.mask
    rw [m,show missing 0 = ∅ by decide]
    simp
  unfold CountScore.cost cost
  rw [mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Int.cast_le.mpr
  rw [fee_eq d _ U a ha,mass,bill]
  apply round_le
  specialize le (CountScore.total (c := K) T.count)
  rw [← Cut.price3_eq] at le
  exact le

def endpoint (U : ℕ) (b : Panel) (z : ℝ) :=
  Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
    (CountScore.root (c := K) T.count 0) (CountScore.root (c := K) T.count 1) (cost T U 1) (meanRest K (cost T U))
    (fun a : Rest K => CountScore.root (c := K) T.count a.val - meanRest K (CountScore.root (c := K) T.count))
    (fun a : Rest K => cost T U a.val - meanRest K (cost T U)) z

theorem sound (U : ℕ) (b : Panel) (test : (stats T U).good b = true) :
    0 < CountScore.total (c := K) T.count ∧ ∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 → endpoint T U b z ≤ -1/125 := by
  rw [stats_eq] at test
  unfold Pair.scoreRow at test
  dsimp only at test
  obtain ⟨hw,hz,hm,hn,lo,hi⟩ := of_decide_eq_true test
  refine ⟨hz,?_⟩
  have ends (z : ℕ) (test : 125 * intScore (J := Rest K) (Fintype.card (Rest K)) 1000
      (CountScore.total (c := K) T.count) (CountScore.mass (c := K) T.count 0) (CountScore.mass (c := K) T.count 1)
      (∑ a : Rest K, (CountScore.mass (c := K) T.count a.val : ℤ)) (∑ a : Rest K, bill T U a.val)
      (bill T U 1) b.M b.V b.T b.B b.N b.hi z (fun a => CountScore.mass (c := K) T.count a.val) (fun a => bill T U a.val)
       ≤ -((Fintype.card (Rest K) : ℤ)*1000^3*CountScore.total (c := K) T.count)) :
      endpoint T U b (z/1000) ≤ -1/125 := by
    have h := intScore_sound (J := Rest K) (Fintype.card (Rest K)) 1000 (CountScore.total (c := K) T.count)
      (CountScore.mass (c := K) T.count 0) (CountScore.mass (c := K) T.count 1) (∑ a : Rest K, (CountScore.mass (c := K) T.count a.val : ℤ)) (∑ a : Rest K, bill T U a.val)
      (bill T U 1) b.M b.V b.T b.B b.N b.hi z (fun a => CountScore.mass (c := K) T.count a.val) (fun a => bill T U a.val)
      (by exact_mod_cast hw) (by decide) (by exact_mod_cast hz)
      (by exact_mod_cast hm) (by exact_mod_cast hn) test
    push_cast at h
    rw [FixedTable.mean_eq (c := K) (fun a => (CountScore.mass (c := K) T.count a : ℝ)),mul_assoc _ (1000:ℝ) (CountScore.total (c := K) T.count : ℝ),
      FixedTable.mean_eq (c := K) (fun a => (bill T U a : ℝ))] at h
    exact h
  rintro _ (rfl|rfl)
  · exact ends _ lo
  exact ends _ hi

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.sound
#print axioms PC000657.Edge.Shared.dominates
