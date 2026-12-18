module
public import FiberTable
public import Certificate
@[expose] public section
namespace PC000657.Tables
open Finset

/-- Every allowed output can be attached to every compatible complete future
in exactly one way. No restrictions on the multiplicities of future words. -/
theorem complete_suffix (full : Bool) (d t b : C) (p q : W)
    (hd : d = 0 ∨ d = 1) (ht : t ≠ 0) (hb : full = true → b ≠ d)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    {Y T : Type} [Fintype Y] [Fintype T] (word : Y → W) (rest : Y → T) (next : T → W)
    (legal : ∀ y, allowedOutput full t b (next (rest y)) (word y))
    (unique : ∀ y z, word y = word z → rest y = rest z → y = z)
    (extend : ∀ u x, allowedOutput full t b (next u) x → ∃ y, word y = x ∧ rest y = u)
    (fp : 0 < ∑ y, count d p (word y)) (fq : 0 < ∑ y, count d q (word y)) :
    (1/2 : ℝ) * ∑ y, |count d p (word y) / (∑ z, count d p (word z)) -
      count d q (word y) / (∑ z, count d q (word z))| ≤ 11/31 := by
  refine suffix verified full d t b p q hd ht hb hp hq word
    (fun i => #{u | next u = i}) ?_ fp fq
  intro x
  let S := univ.filter fun u => allowedOutput full t b (next u) x
  have eq : #{y | word y = x} = S.card := by
    apply card_bij (fun y _ => rest y)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2 ▸ legal y⟩
    · intro y hy z hz h
      exact unique y z ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) h
    · intro u hu
      obtain ⟨y,hy,e⟩ := extend u x (mem_filter.mp hu).2
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩
  rw [eq, card_eq_sum_card_fiberwise (s := S) (f := next) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  by_cases e : allowedOutput full t b i x
  · rw [ite_eq_left e]
    congr 1
    ext u
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.symm ▸ e,h⟩⟩
  · rw [ite_eq_right e, card_eq_zero, filter_eq_empty_iff]
    intro u hu h
    exact e (h ▸ (mem_filter.mp hu).2)

end PC000657.Tables
#print axioms PC000657.Tables.complete_suffix
