module
public import Tables
@[expose] public section
namespace PC000657.Tables
open Finset Envelope

noncomputable def count (d : C) (p x : W) : ℝ := Balance.ways 0 d p.1 p.2 x.1 x.2

/-- The two laws are on complete suffixes. Multiplicities count all future
assignments compatible with each output word. -/
theorem suffix (cert : valid) (full : Bool) (d t b : C) (p q : W)
    (hd : d = 0 ∨ d = 1) (ht : t ≠ 0) (hb : full = true → b ≠ d)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    {Y : Type} [Fintype Y] (word : Y → W) (w : W → ℕ)
    (hist : ∀ x, #{y | word y = x} = ∑ i, if allowedOutput full t b i x then w i else 0)
    (fp : 0 < ∑ y, count d p (word y)) (fq : 0 < ∑ y, count d q (word y)) :
    (1/2 : ℝ) * ∑ y, |count d p (word y) / (∑ z, count d p (word z)) -
      count d q (word y) / (∑ z, count d q (word z))| ≤ 11/31 := by
  let h (x : W) : ℝ := #{y | word y = x}
  let r (i : W) : ℝ := w i
  have eq (a : W) : mix r (realRow (table full d t b a)) = fun x => h x * count d a x := by
    funext x
    unfold mix h
    rw [hist, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases e : allowedOutput full t b i x <;> simp [r, realRow, table, count, e]
  have massEq (a : W) : ∑ y, count d a (word y) = ∑ x, h x * count d a x := by
    rw [← sum_fiberwise (univ : Finset Y) word]
    apply sum_congr rfl
    intro x _
    unfold h
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  apply physical_bound word _ _ h (fun _ => rfl)
  have k := contraction cert full d t b p q hd ht hb hp hq r (fun i => Nat.cast_nonneg _)
  rw [massEq] at fp fq
  simp only [eq] at k
  exact k fp fq

end PC000657.Tables
#print axioms PC000657.Tables.suffix
