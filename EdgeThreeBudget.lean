module
public import EdgeTrade
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

variable {y : exterior L} {p q : Pins L}
theorem base_eq (e : AtEdge v y p q) :
    base p v = base q v := by
  have eq (i : L.erase v.val) (z : exterior (L.erase v.val))
      (adj : latticeDistance i.val z.val = 1) : after p v 0 i z = after q v 0 i z := by
    unfold after
    split
    · rfl
    · by_contra ne
      exact (mem_erase.mp i.property).1 (e.2 _ _ adj ne).1
  ext r
  simp only [base,mem_filter,mem_univ,true_and]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun z =>
    forall_congr' fun adj => by rw [eq i z adj]

def cap (d : ℕ) : ℝ := 250 * (d : ℝ) + 115 * ((d/2 : ℕ) : ℝ)

theorem cap_sum (hd : outgoing v = 3) : ∑ i : KidAt v, cap (deg i) ≤ 865 := by
  have h : ∑ i : KidAt v, deg i = 3 := by
    rw [outgoing,← sum_coe_sort] at hd
    exact hd
  have b : 2 * (∑ i : KidAt v, deg i / 2) ≤ 3 := by
    rw [mul_sum,← h]
    exact sum_le_sum fun i _ => by omega
  have b' : (∑ i : KidAt v, deg i / 2) ≤ 1 := by omega
  unfold cap
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,h]
  linarith [show ((∑ i : KidAt v, deg i / 2 : ℕ) : ℝ) ≤ 1 by exact_mod_cast b']

theorem fee_cap (p : Pins L) (a : Fin 5) (i : KidAt v) (le : deg i ≤ 2) :
    500 * fee p a i * (configurations (after p v a)).card ≤
    cap (deg i) * (configurations (after p v a)).card + 620 * (deviation p v a i).card := by
  have hz := Nat.cast_nonneg (α := ℝ) (configurations (after p v a)).card
  have hj := Nat.cast_nonneg (α := ℝ) (deviation p v a i).card
  unfold fee
  split
  · rename_i ok
    have b : ((configurations (after p v a)).card : ℝ) ≤
        3 * (2 ^ deg i * (deviation p v a i).card) := by
      exact_mod_cast deviation_bound p v a i ok le
    rcases show deg i = 0 ∨ deg i = 1 ∨ deg i = 2 by omega with h|h|h <;>
      norm_num [cap,h] at b ⊢ <;> linarith
  rcases show deg i = 0 ∨ deg i = 1 ∨ deg i = 2 by omega with h|h|h <;>
    norm_num [cap,h]
  linarith

theorem total_fee (p : Pins L) (a : Fin 5) (le : ∀ i : KidAt v, deg i ≤ 2)
    (hd : outgoing v = 3) :
    500 * (∑ i : KidAt v, fee p a i) * (configurations (after p v a)).card ≤
      620 * (base p v).card + 248 * (configurations (after p v a)).card := by
  have h := sum_le_sum (s := univ) fun i _ => fee_cap p a i (le i)
  rw [← sum_mul,← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,← Nat.cast_sum] at h
  have d : ((configurations (after p v a)).card : ℝ) +
      ((∑ i, (deviation p v a i).card : ℕ) : ℝ) ≤ (base p v).card := by
    exact_mod_cast deviation_sum p v a
  have hz := Nat.cast_nonneg (α := ℝ) (configurations (after p v a)).card
  linarith only [h,d,hz,mul_le_mul_of_nonneg_right (cap_sum hd) hz]

theorem three_budget (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (allow : allowed q v (p v y))
    (k : (children v).card = 3) (le : ∀ i : KidAt v, deg i ≤ 2)
    (hd : outgoing v = 3) : Budget p q v y := by
  refine ⟨fun _ => ∑ i : KidAt v, fee p (p v y) i,?_,?_⟩
  · intro a _ _
    obtain ⟨n,P,x,h₁,h₂,h₃,h₄⟩ := (canonical v).route p a (p v y)
    exact ⟨n,P,x,h₁,h₂,h₃,h₄.trans (cost_fee le p _ _)⟩
  have mass := base_bound q v y e.1 k (p v y) ne
  rw [← base_eq e,← after_config e] at mass
  have pos : (0:ℝ) < (configurations q).card := by exact_mod_cast card_pos.mpr (feasible q)
  have eq : ((configurations q).filter fun σ => σ v = p v y).card =
      (configurations (after q v (p v y))).card := by
    simpa using delete_count q v _ allow (fun _ => True)
  rw [← sum_mul,lost_mass e ord,loss_root e ord,rootMass,eq,← after_config e,
    div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith only [mass,total_fee p (p v y) le hd]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.three_budget
