module
public import EdgeAM
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

variable {y : exterior L} {p q : Pins L}

theorem am_scalar {P Q T U : ℝ} (hp : 0 < P) (ht : 0 < T)
    (ord : P ≤ Q) (eq : P + T = Q + U) (mass : 9*T ≤ 4*Q + 2*U) :
    (1/P-1/Q) * (19/10*T) + (13/50*T+6/5*U)/P ≤ 9/10 := by
  have hq := hp.trans_le ord
  have h1 : 0 ≤ 173/200*T-3/4*U := by linarith
  have h2 : 173/200*T-3/4*U ≤ 9/10*P-13/50*T-6/5*U := by linarith
  have h3 : 9/4*T-1/2*U ≤ Q := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 h1
  have h5 := mul_le_mul_of_nonneg_right h2 hq.le
  have h6 := congrArg (fun x : ℝ => x*T) eq
  field_simp
  linarith only [h4,h5,h6,sq_nonneg (75*U-22*T),sq_nonneg T]

theorem am_price (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (k : (children v).card = 3)
    (f : Fin 5 → ℝ)
    (main : Z (after p v (q v y)) * f (q v y) ≤
      13/50*Z (after p v (p v y))+6/5*Z (after p v (q v y)))
    (otherCost : ∀ i, i ≠ p v y → i ≠ q v y →
      Z (after p v i) * f i ≤ 19/30*Z (after p v (p v y))) :
    (∑ i ∈ univ.erase (p v y), delta p q v i * f i) ≤ 9/10 := by
  have allow (r : Pins L) (c : Fin 5) (h : c ≠ r v y) : allowed r v c := by
    have empty : slots v y.val = ∅ := card_eq_zero.mp (by have := slot_count v y e.1; omega)
    intro z hz
    by_cases f : z.val = y.val
    · rw [show z = y from Subtype.ext f]; exact h
    exact (freeSlot r v y.val c).mp (by simp [banned,empty]) z hz f
  have count (r : Pins L) (c : Fin 5) (h : c ≠ r v y) :
      rootMass r v c = ((configurations (after r v c)).card : ℝ) / (configurations r).card := by
    have h' := delete_count r v c (allow r c h) (fun _ => True)
    simp only [filter_true] at h'
    rw [rootMass,h']
  have zero : rootMass q v (q v y) = 0 := by
    have empty : ((configurations q).filter fun σ => σ v = q v y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro σ hs
      exact (show valid q σ from (mem_filter.mp hs).2).2 v y e.1
    simp [rootMass,empty]
  let S := (univ.erase (p v y)).erase (q v y)
  have hb : q v y ∈ univ.erase (p v y) := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have size : S.card = 3 := by unfold S; rw [card_erase_of_mem hb]; simp
  have rel : Z p ≤ Z q := Nat.cast_le.mpr ord
  have eq : Z p + Z (after p v (p v y)) = Z q + Z (after p v (q v y)) := by
    unfold Z
    rw [← Nat.cast_add,← Nat.cast_add,← after_sum p v y e.1 k,← after_sum q v y e.1 k]
    simp only [after_config e,sum_erase_add _ _ (mem_univ _)]
  have rem : (∑ i ∈ S, delta p q v i * f i) ≤
      (1/Z p-1/Z q) * (19/10*Z (after p v (p v y))) := by
    have h := sum_le_sum (s := S) fun i hi =>
      otherCost i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    rw [sum_const,size,nsmul_eq_mul] at h
    have le := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_div_le_one_div_of_le (zpos p) rel))
    rw [mul_sum] at le
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (le.trans (le_of_eq ?_))
    · intro i hi
      obtain ⟨nq,t⟩ := mem_erase.mp hi
      rw [delta,count p i (mem_erase.mp t).1,count q i nq,← after_config e]
      unfold Z
      ring
    push_cast
    ring
  have front : delta p q v (q v y) * f (q v y) ≤
      (13/50*Z (after p v (p v y))+6/5*Z (after p v (q v y)))/Z p := by
    rw [delta,zero,sub_zero,count p _ ne.symm,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right main (zpos _).le
  rw [← sum_erase_add _ _ hb]
  exact (add_le_add rem front).trans (am_scalar (zpos _) (zpos _) rel eq (two_color_bound e k ne))

theorem pinned_degree (p : Pins L) (a : Fin 5) (i : KidAt v)
    (h : ¬ pinOK p v (child i) a) : deg i ≤ 2 := by
  have count := slot_count (child i) (rootSlot i) (child_level i)
  change (slots (child i) v.val).card + deg i = 3 at count
  by_contra big
  have empty : slots (child i) v.val = ∅ := card_eq_zero.mp (by omega)
  exact h ((freeSlot (after p v 0) (child i) v.val a).mp (by simp [banned,empty]))

theorem am_contraction (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (k : (children v).card = 3)
    (pin : ∀ i : KidAt v, ¬ pinOK p v (child i) (p v y)) :
    (∑ i ∈ univ.erase (p v y), delta p q v i * (canonical v).cost p i (p v y)) ≤ 9/10 := by
  have le (i : KidAt v) := pinned_degree p (p v y) i (pin i)
  apply am_price e ord ne k
  · linarith only [pinned_cost p (q v y) (p v y) k pin le (3/5),zpos (after p v (p v y))]
  intro i _ _
  linarith only [pinned_cost p i (p v y) k pin le (3/4),zpos (after p v (p v y))]

theorem am_budget (e : AtEdge v y p q)
    (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (k : (children v).card = 3)
    (pin : ∀ i : KidAt v, ¬ pinOK p v (child i) (p v y)) : Budget p q v y :=
  ⟨fun i => (canonical v).cost p i (p v y),fun i _ _ => (canonical v).route p i (p v y),
    (am_contraction e ord ne k pin).trans (show (9:ℝ)/10 ≤ 124/125 by norm_num)⟩

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.am_contraction
#print axioms PC000657.Edge.Fiber.am_budget
