module
public import EdgeParity
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem product_bound (p : Pins L) (v : L) (k : (children v).card = 3) (r : RestMap v)
    (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S) :
    5 * (↑(∏ i, (options p v r i).card) : ℝ) ≤
    4 * (∑ b ∈ S, (↑(∏ i, (options p v r i \ {b}).card) : ℝ)) +
    2 * (↑(∏ i, (options p v r i \ {a}).card) : ℝ) := by
  obtain ⟨i,j,l,ij,il,jl,eq⟩ := card_eq_three.mp
    (show (univ : Finset ↥(children v)).card = 3 by simp [k])
  have e (f : ↥(children v) → ℕ) : (∏ x, f x) = f i * f j * f l := by
    rw [eq,prod_insert (by simp [ij,il]),prod_pair jl,mul_assoc]
  simp only [e,Nat.cast_mul]
  exact palette_bound _ _ _ (two p v r i) (two p v r j) (two p v r l) S hs a na

theorem aggregate_bound (p : Pins L) (v : L) (k : (children v).card = 3)
    (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S) :
    5 * ((base p v).card : ℝ) ≤
      4 * (∑ b ∈ S, ((configurations (after p v b)).card : ℝ)) +
      2 * (configurations (after p v a)).card := by
  have h := sum_le_sum (s := layers p v) fun r _ => product_bound p v k r S hs a na
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_comm] at h
  -- Normalize all sums of natural counts before applying the fiber identities.
  simpa only [← Nat.cast_sum,sum_base,sum_after] using h

theorem after_sum (q : Pins L) (v : L) (y : exterior L) (adj : latticeDistance v.val y.val = 1)
    (k : (children v).card = 3) :
    ∑ b ∈ univ.erase (q v y), (configurations (after q v b)).card =
      (configurations q).card := by
  have allow (b) (hb : b ∈ univ.erase (q v y)) : allowed q v b := by
    have empty : slots v y.val = ∅ := card_eq_zero.mp (by have := slot_count v y adj; omega)
    intro z hz
    by_cases e : z.val = y.val
    · rw [show z = y from Subtype.ext e]
      exact (mem_erase.mp hb).1
    exact (freeSlot q v y.val b).mp (by simp [banned,empty]) z hz e
  calc
    _ = ∑ b ∈ univ.erase (q v y), ((configurations q).filter fun σ => σ v = b).card := by
      apply sum_congr rfl
      intro b hb
      simpa using (delete_count q v b (allow b hb) (fun _ => True)).symm
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      apply congrArg card
      refine filter_true_of_mem fun σ h => mem_erase.mpr ⟨?_,mem_univ _⟩
      exact (show valid q σ from (mem_filter.mp h).2).2 v y adj

theorem base_bound (q : Pins L) (v : L) (y : exterior L) (adj : latticeDistance v.val y.val = 1)
    (k : (children v).card = 3) (a : Fin 5) (ne : a ≠ q v y) :
    5 * ((base q v).card : ℝ) + 2 * (configurations (after q v a)).card ≤
      4 * (configurations q).card := by
  let S := (univ.erase (q v y)).erase a
  have ha : a ∈ univ.erase (q v y) := mem_erase.mpr ⟨ne,mem_univ _⟩
  have sz : S.card = 3 := by unfold S; rw [card_erase_of_mem ha]; simp
  have h := aggregate_bound q v k S sz a (notMem_erase _ _)
  have eq : (∑ b ∈ S, ((configurations (after q v b)).card : ℝ)) +
      (configurations (after q v a)).card = (configurations q).card := by
    rw [← Nat.cast_sum,← Nat.cast_add,show S = (univ.erase (q v y)).erase a from rfl,
      sum_erase_add _ _ ha,after_sum q v y adj k]
  linarith only [eq,h]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.base_bound
