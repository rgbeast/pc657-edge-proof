module
public import EdgeOrder
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L M : Finset Vertex} {W O : Type} [Fintype W] [Fintype O]

/-- Each switch has three counts measured against one common denominator. -/
structure StepData (W : Type) where
  x : W → ℝ
  y : W → ℝ
  m : W → ℝ

namespace StepData
variable (D : StepData W)
def represents (μ : Mix W) (Z : ℝ) (a b : Pins M) : Prop :=
  (∀ i, 0 ≤ D.m i) ∧
  μ.E D.x = (configurations a).card / Z ∧
  μ.E D.y = (configurations b).card / Z ∧
  μ.E D.m = (configurations a ∩ configurations b).card / Z

def upper (u : ℝ) (i : W) :=
  1 - 2*u*Real.sqrt (D.m i) + u^2*max (D.x i) (D.y i)

theorem estimate (μ : Mix W) (u Z : ℝ) (hz : 0 < Z) (a b : Pins M)
    (data : D.represents μ Z a b) : loss a b ≤ μ.E (D.upper u) := by
  obtain ⟨pos,xx,yy,mm⟩ := data
  have den : 0 < max (μ.E D.x) (μ.E D.y) := by
    apply lt_of_lt_of_le _ (le_max_left ..)
    rw [xx]
    exact div_pos (by exact_mod_cast card_pos.mpr (feasible a)) hz
  have h := μ.envelope D.m D.x D.y u pos den
  have mx (A B : ℝ) : max (A/Z) (B/Z) = max A B / Z := by
    rcases le_total A B with e|e
    · rw [max_eq_right e,max_eq_right (div_le_div_of_nonneg_right e hz.le)]
    · rw [max_eq_left e,max_eq_left (div_le_div_of_nonneg_right e hz.le)]
  rw [xx,yy,mm,mx,div_div_div_cancel_right₀ hz.ne'] at h
  exact h
end StepData

theorem Mix.exchange (μ : Mix W) (ν : Mix O) (f : O → W → ℝ) :
    ν.E (fun o => μ.E (f o)) = μ.E (fun i => ν.E (fun o => f o i)) := by
  unfold Mix.E
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun o _ => mul_left_comm _ _ _

theorem Mix.over_range (μ : Mix W) (n : ℕ) (f : ℕ → W → ℝ) :
    μ.E (fun i => ∑ j ∈ range n, f j i) = ∑ j ∈ range n, μ.E (f j) := by
  simp only [Mix.E,mul_sum]
  exact sum_comm

variable {v : L}

def StepRows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (C : W → ℝ) : Prop :=
  ∃ (u : ℝ) (D : O → ℕ → StepData W),
    (∀ o j, j < (orders o).n → (D o j).represents μ Z
      ((orders o).state p c b j) ((orders o).state p c b (j+1))) ∧
    (∀ i, ν.E (fun o => ∑ j ∈ range (orders o).n,
      (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper u i) ≤ C i)

theorem cost_of_rows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (hz : 0 < Z) (C : W → ℝ)
    (data : StepRows μ ν orders p c b Z C) :
    ν.E (fun o => (orders o).cost p c b) ≤ μ.E C := by
  obtain ⟨u,D,rep,upper⟩ := data
  let F (o : O) (j : ℕ) (i : W) :=
    (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper u i
  let G (o : O) (i : W) := ∑ j ∈ range (orders o).n, F o j i
  refine le_trans ?_ (μ.mono (f := fun i => ν.E (fun o => G o i)) upper)
  rw [← Mix.exchange μ ν G]
  apply ν.mono
  intro o
  unfold G Schedule.cost
  rw [Mix.over_range]
  apply sum_le_sum
  intro j hj
  unfold F
  rw [Mix.scale,mul_comm]
  exact mul_le_mul_of_nonneg_left ((D o j).estimate μ u Z hz _ _
    (rep o j (mem_range.mp hj))) (Nat.cast_nonneg _)

end
end PC000657.Edge
#print axioms PC000657.Edge.cost_of_rows
