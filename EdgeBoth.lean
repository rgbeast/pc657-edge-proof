module
public import EdgeThreeBudget
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem both_columns (A B C : Palette) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : 2 ≤ C.card) (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S)
    (u : Fin 5) (nu : u ∉ insert a S) :
    7 * volume A B C ≤ 4 * (∑ b ∈ S, removed A B C b) +
      2 * removed A B C a + 2 * removed A B C u := by
  have h := sum_le_sum (s := S) fun b _ => (column_bounds A B C ha hb hc b).1
  rw [sum_const,hs,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h
  have eq : insert u (insert a S) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem nu,card_insert_of_notMem na,hs]
    simp
  have total := penalty_sum A B C
  rw [← eq,sum_insert nu,sum_insert na] at total
  norm_num at h
  linarith only [h,total,(column_bounds A B C ha hb hc a).2,
    (column_bounds A B C ha hb hc u).2]

theorem both_product (p : Pins L) (v : L) (k : (children v).card = 3) (r : RestMap v)
    (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S) (u : Fin 5) (nu : u ∉ insert a S) :
    7 * (↑(∏ i, (options p v r i).card) : ℝ) ≤
    4 * (∑ b ∈ S, (↑(∏ i, (options p v r i \ {b}).card) : ℝ)) +
    2 * (↑(∏ i, (options p v r i \ {a}).card) : ℝ) +
    2 * (↑(∏ i, (options p v r i \ {u}).card) : ℝ) := by
  obtain ⟨i,j,l,ij,il,jl,eq⟩ := card_eq_three.mp
    (show (univ : Finset ↥(children v)).card = 3 by simp [k])
  have e (f : ↥(children v) → ℕ) : (∏ x, f x) = f i * f j * f l := by
    rw [eq,prod_insert (by simp [ij,il]),prod_pair jl,mul_assoc]
  simp only [e,Nat.cast_mul]
  exact both_columns _ _ _ (two p v r i) (two p v r j) (two p v r l) S hs a na u nu

theorem both_aggregate (p : Pins L) (v : L) (k : (children v).card = 3)
    (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S) (u : Fin 5) (nu : u ∉ insert a S) :
    7 * ((base p v).card : ℝ) ≤
      4 * (∑ b ∈ S, ((configurations (after p v b)).card : ℝ)) +
      2 * (configurations (after p v a)).card + 2 * (configurations (after p v u)).card := by
  have h := sum_le_sum (s := layers p v) fun r _ => both_product p v k r S hs a na u nu
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm] at h
  -- Normalize all sums of natural counts before applying the fiber identities.
  simpa only [← Nat.cast_sum,sum_base,sum_after] using h

theorem two_color_bound (e : AtEdge v y p q) (k : (children v).card = 3)
    (ne : p v y ≠ q v y) :
    9 * ((configurations (after p v (p v y))).card : ℝ) ≤
      4 * (configurations q).card + 2 * (configurations (after p v (q v y))).card := by
  let S := (univ.erase (q v y)).erase (p v y)
  have ha : p v y ∈ univ.erase (q v y) := mem_erase.mpr ⟨ne,mem_univ _⟩
  have sz : S.card = 3 := by unfold S; rw [card_erase_of_mem ha]; simp
  have nu : q v y ∉ insert (p v y) S := by simp [S,ne.symm]
  have h := both_aggregate p v k S sz _ (notMem_erase _ _) _ nu
  have eq : (∑ b ∈ S, ((configurations (after p v b)).card : ℝ)) +
      (configurations (after p v (p v y))).card = (configurations q).card := by
    rw [← Nat.cast_sum,← Nat.cast_add,show S = (univ.erase (q v y)).erase (p v y) from rfl,
      sum_erase_add _ _ ha]
    simp only [after_config e,after_sum q v y e.1 k]
  have sub : ((configurations (after p v (p v y))).card : ℝ) ≤ (base p v).card :=
    Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (deviation_sum p v (p v y)))
  linarith only [eq,h,sub]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.two_color_bound
