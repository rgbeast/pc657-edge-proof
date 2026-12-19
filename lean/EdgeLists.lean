module
public import EdgeDual
public import Mathlib.Data.Finset.Powerset
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section

/-- Every retained symbol has the same multiplicity among minimal sublists. -/
theorem multiplicity {α : Type} [DecidableEq α] (L : Finset α) (x : α)
    (hx : x ∈ L) (k : ℕ) :
    ((L.powersetCard (k+1)).filter fun A => x ∈ A).card = (L.card-1).choose k := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  apply card_bij (fun A _ => A.erase x)
  · intro A h
    obtain ⟨hA, hxA⟩ := mem_filter.mp h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub, by
      rw [card_erase_of_mem hxA,card,Nat.add_sub_cancel]⟩
  · intro A hA B hB eq
    rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2,eq]
  · intro B hB
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hB
    have no : x ∉ B := fun hxB => notMem_erase _ _ (sub hxB)
    refine ⟨insert x B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      mem_insert_self _ _⟩,erase_insert no⟩
    · exact insert_subset hx (sub.trans (erase_subset _ _))
    · rw [card_insert_of_notMem no,card]

/-- Use any test function, for example the indicator of avoiding two
specified child colors. The coefficient is independent of that test. -/
theorem expandList {α : Type} [DecidableEq α] (L : Finset α) (k : ℕ)
    (hk : k < L.card) (f : α → ℝ) :
    ∑ x ∈ L, f x =
      (∑ A ∈ L.powersetCard (k+1), ∑ x ∈ A, f x) / ((L.card-1).choose k : ℝ) := by
  have pos : 0 < ((L.card-1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ L.card-1 by omega)
  rw [eq_div_iff pos.ne']
  have eq (A : Finset α) (h : A ∈ L.powersetCard (k+1)) :
      ∑ x ∈ A, f x = ∑ x ∈ L, if x ∈ A then f x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp h).1]
  rw [sum_congr rfl eq, sum_comm, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiplicity L x hx, mul_comm]

variable {Ω : Type} [Fintype Ω]
def normalize (w Z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < Z i)
    (ht : 0 < ∑ i, w i * Z i) : Mix Ω where
  w i := w i*Z i / ∑ j, w j*Z j
  pos i := div_nonneg (mul_nonneg (hw i) (hz i).le) ht.le
  norm := by rw [← sum_div, div_self ht.ne']

/-- A single mixture simultaneously represents every coordinate of the
normalized count tensor. The weights never depend on X. -/
theorem coordinate (w Z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < Z i)
    (ht : 0 < ∑ i, w i * Z i) (X : Ω → ℝ) :
    (normalize w Z hw hz ht).E (fun i => X i/Z i) =
      (∑ i, w i*X i)/(∑ i, w i*Z i) := by
  unfold Mix.E
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  simp only [normalize,div_mul_div_comm]
  rw [mul_right_comm, mul_div_mul_right _ _ (hz i).ne']

end
end PC000657.Edge
#print axioms PC000657.Edge.expandList
#print axioms PC000657.Edge.coordinate
