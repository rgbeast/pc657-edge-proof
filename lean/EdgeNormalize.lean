module
public import EdgeProject
public import EdgeLists
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def rootTotal (p q : Pins L) (v : L) (f : Word v → ℝ) : ℝ :=
  ∑ c, if usable p q v c then
    ∑ x, if avoids v (fun _ => c) x then f x else 0
  else 0

theorem rootTotal_eq (e : AtEdge v y p q) :
    rootTotal p q v (fun x => (wordCount p v x : ℝ)) = (released p q).card := by
  have h : ∑ c, ((released p q).filter (fun σ => σ v = c)).card = (released p q).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  unfold rootTotal
  rw [← h,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  by_cases ok : usable p q v c
  · rw [ite_eq_left ok,released_count e c ok,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  · rw [ite_eq_right ok]
    have zero := excluded p q v c ok
    unfold cavity at zero
    exact ((div_eq_zero_iff.mp zero).resolve_right (release_pos p q).ne').symm

variable {W : Type} [Fintype W]

theorem rootTotal_linear (p q : Pins L) (v : L) (w : W → ℝ) (f : W → Word v → ℝ) :
    (∑ i, w i * rootTotal p q v (f i)) =
    rootTotal p q v (fun x => ∑ i, w i*f i x) := by
  unfold rootTotal
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  split
  · simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split <;> simp
  · simp

/-- Raw nonnegative combinations of child-word weights. -/
structure Raw (p q : Pins L) (v : L) (W : Type) [Fintype W] where
  w : W → ℝ
  f : W → Word v → ℝ
  coeff : ∀ i, 0 ≤ w i
  pos : ∀ i x, 0 ≤ f i x
  total : ∀ i, 0 < rootTotal p q v (f i)
  decomp : ∀ x, ∑ i, w i*f i x = (wordCount p v x : ℝ)

namespace Raw
variable (A : Raw p q v W)

theorem total_eq (e : AtEdge v y p q) :
    ∑ i, A.w i * rootTotal p q v (A.f i) = (released p q).card := by
  rw [rootTotal_linear]
  simpa only [A.decomp] using rootTotal_eq e

def toMix (e : AtEdge v y p q) : WordMix p q v W := by
  have ht : 0 < ∑ i, A.w i * rootTotal p q v (A.f i) := by
    rw [A.total_eq e]
    exact release_pos p q
  refine ⟨normalize A.w _ A.coeff A.total ht,
    fun x i => A.f i x / rootTotal p q v (A.f i),
    fun x i => div_nonneg (A.pos i x) (A.total i).le,?_⟩
  intro x
  rw [coordinate A.w _ A.coeff A.total ht (fun i => A.f i x),A.decomp,A.total_eq e]

end Raw
end
end PC000657.Edge
#print axioms PC000657.Edge.Raw.total_eq
#print axioms PC000657.Edge.Raw.toMix
