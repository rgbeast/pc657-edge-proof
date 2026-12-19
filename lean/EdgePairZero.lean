module
public import EdgePairFast
@[expose] public section
namespace PC000657.Edge.Pair
open Pool

def rawColumn (x y : ℕ) (a : Fin 5) := unpack x a + 32 * unpack y a

theorem column_eq (m d h x y : ℕ) (a : Fin 5) :
    (row m d h x y).column a = 2 * rawColumn x y a := by
  unfold Compact.column
  erw [Fin.sum_univ_two]
  have z : colors 0 = ∅ := by decide +kernel
  simp only [row,z,Finset.notMem_empty,↓reduceIte,add_zero]
  change 1 * (2 * unpack x a) + 32 * (2 * unpack y a) = _
  unfold rawColumn
  ring

def sorted (m x y : ℕ) :=
  let c := rawColumn x y
  decide (c 3 ≤ c 2) && (m == 16 || decide (c 4 ≤ c 3))

theorem sorted_of_ordered {m x y d h : ℕ} (hm : m = 2 ∨ m = 16)
    (o : (row m d h x y).ordered = true) : sorted m x y = true := by
  simp only [Compact.ordered,Bool.and_eq_true,decide_eq_true_eq,column_eq] at o
  simp only [key] at o
  simp only [sorted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  rcases hm with rfl|rfl
  · have p := o.1.1 (by decide +kernel) (by decide +kernel)
    have q := o.1.2 (by decide +kernel) (by decide +kernel)
    exact ⟨by omega,Or.inr (by omega)⟩
  have p := o.1.1 (by decide +kernel) (by decide +kernel)
  exact ⟨by omega,Or.inl rfl⟩

def zeroTest (m h U : ℕ) (bs : List Panel) (x y : ℕ) :=
  !sorted m x y || bs.all (direct m 0 h U (unpack x) (unpack y))

theorem zero_sound {m h U : ℕ} {u : Tree} {bs : List Panel} (hm : m = 2 ∨ m = 16)
    (cu : covers 3 h u = true)
    (pass : (pool30.values.all fun x => u.values.all (zeroTest m h U bs x)) = true) :
    ∀ b ∈ bs, IntegerChecks ⟨key m 0 h,U,bs⟩ b := by
  apply sound covers30 cu
  rw [← directTest_eq]
  refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
  have ok := List.all_eq_true.mp (List.all_eq_true.mp pass x hx) y hy
  unfold directTest
  by_cases o : (row m 0 h x y).ordered = true
  · simpa only [zeroTest,sorted_of_ordered hm o,o] using ok
  simp [o]

end PC000657.Edge.Pair
#print axioms PC000657.Edge.Pair.zero_sound
