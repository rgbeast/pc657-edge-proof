module
public import Envelope
public import Alternatives

@[expose] public section
namespace PC000657.Envelope
open Finset

/-- Grouping full suffixes by output preserves TV if the likelihood is
constant within each group on both sides. Empty groups are allowed. -/
theorem suffix_tv {Y X : Type} [Fintype Y] [Fintype X] [DecidableEq X]
    (word : Y → X) (f g : X → ℝ) (F G : ℝ) :
    (1/2:ℝ) * ∑ y, |f (word y) / F - g (word y) / G| =
    (1/2:ℝ) * ∑ x, |(#{y | word y = x} : ℝ) * f x / F -
      (#{y | word y = x} : ℝ) * g x / G| := by
  rw [← sum_fiberwise (univ : Finset Y) word]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

/-- The fixed-coordinate test for a three-row bridge. -/
theorem cross_half {X : Type} [Fintype X] [Nonempty X] (f g : X → ℝ)
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (cross : ∀ i j, f i * g j ≤ 9 * g i * f j) :
    (1/2:ℝ) * ∑ x, |f x / (∑ y, f y) - g x / (∑ y, g y)| ≤ 1/2 := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => f i / g i) univ_nonempty
  let c := f m / (3 * g m)
  have cp : 0 < c := div_pos (pf m) (mul_pos (by norm_num) (pg m))
  have a (i) : f i ≤ 3 * (c * g i) := by
    have h := (div_le_div_iff₀ (pg i) (pg m)).mp (hm i (mem_univ _))
    unfold c
    have := pg m
    field_simp
    linarith
  have b (i) : c * g i ≤ 3 * f i := by
    unfold c
    have := pg m
    field_simp
    linarith only [cross m i]
  have bound := Transfer.ratios f (fun x => c * g x)
    (sum_pos (fun i _ => pf i) univ_nonempty)
    (sum_pos (fun i _ => mul_pos cp (pg i)) univ_nonempty) (by norm_num : (1:ℝ)<3) a b
  rw [← mul_sum] at bound
  simp only [mul_div_mul_left _ _ cp.ne'] at bound
  exact bound.trans (by norm_num)


lemma paired {α : Type} [Fintype α] [Nontrivial α] (p : α → ℝ)
    (h : ∀ i j, i ≠ j → 0 ≤ p i + p j) : 0 ≤ ∑ i, p i := by
  classical
  apply Balance.grouped (fun _ => ())
  · intro i _
    obtain ⟨j,ne⟩ := exists_ne i
    exact ⟨j,rfl,ne.symm⟩
  · exact fun i j _ ne _ => h i j ne

variable {I X : Type} [Fintype I] [Fintype X]

/-- When both outputs of a split column are active they may be
varied independently with all other suffix colors fixed. -/
theorem rectangle [Nontrivial I] [Nontrivial X] (p : I → X → ℝ)
    (h : ∀ i j x y, i ≠ j → x ≠ y →
      0 ≤ (p i x + p j x) + (p i y + p j y)) :
    0 ≤ ∑ i, ∑ x, p i x := by
  apply paired
  intro i j ne
  rw [← sum_add_distrib]
  exact paired _ (fun x y hxy => h i j x y ne hxy)

/-- A suffix made of arbitrary complete fillings can be reduced to counts
at its first word when both laws give constant weight in each fiber. -/
theorem physical_bound {Y : Type} [Fintype Y] [DecidableEq X]
    (word : Y → X) (f g : X → ℝ) (h : X → ℝ)
    (eq : ∀ x, h x = (#{y | word y = x} : ℝ))
    {q : ℝ}
    (bound : (1/2:ℝ) * ∑ x, |h x * f x / (∑ u, h u * f u) -
      h x * g x / (∑ u, h u * g u)| ≤ q) :
    (1/2:ℝ) * ∑ y, |f (word y) / (∑ z, f (word z)) -
      g (word y) / (∑ z, g (word z))| ≤ q := by
  have total' (k : X → ℝ) : ∑ y, k (word y) = ∑ x, h x * k x := by
    rw [← sum_fiberwise (univ : Finset Y) word]
    apply sum_congr rfl
    intro x _
    rw [eq, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [suffix_tv, total', total']
  simp_rw [← eq]
  exact bound

end PC000657.Envelope

namespace PC000657.Square
open Balance

/-- The output colors must avoid the cap and the right pin. -/
def outputs : List (C × C) :=
  (List.finRange 5).flatMap fun x =>
    ((List.finRange 5).filter fun y =>
      x != y && x != 1 && x != 2 && y != 2 && y != 1).map fun y => (x,y)

def row (i j : C) : List ℕ := outputs.map fun p => ways 0 0 i j p.1 p.2

theorem witness :
    outputs = [(0,3),(0,4),(3,0),(3,4),(4,0),(4,3)] ∧
    row 3 4 = [4,7,7,7,4,2] ∧ row 4 3 = [7,4,4,2,7,7] ∧
    (row 3 4).sum = 31 ∧ (row 4 3).sum = 31 ∧
    (((row 3 4).zipWith (fun i j => ((i:ℤ) - j).natAbs) (row 4 3)).sum : ℚ) /
      (2 * (row 3 4).sum) = 11/31 := by
  decide +kernel

end PC000657.Square

#print axioms PC000657.Envelope.suffix_tv
#print axioms PC000657.Envelope.cross_half
#print axioms PC000657.Square.witness
#print axioms PC000657.Envelope.rectangle
#print axioms PC000657.Envelope.physical_bound
