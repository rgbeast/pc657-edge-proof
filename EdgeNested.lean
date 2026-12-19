module
public import EdgeTrade
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

variable {y : exterior L} {p q : Pins L}

def logCount (p : Pins L) : ℝ := Real.log (configurations p).card

theorem log_step (sub : configurations p ⊆ configurations q) {d m : ℕ} (le : d ≤ m) :
    loss p q * d ≤ (logCount q - logCount p) * m := by
  have hp : (0:ℝ) < (configurations p).card := by exact_mod_cast card_pos.mpr (feasible p)
  have hq : (0:ℝ) < (configurations q).card := by exact_mod_cast card_pos.mpr (feasible q)
  have rel : ((configurations p).card : ℝ) ≤ (configurations q).card :=
    Nat.cast_le.mpr (card_le_card sub)
  have l := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at l
  rw [loss, inter_eq_left.mpr sub,max_eq_right rel,logCount,logCount]
  exact mul_le_mul (by linarith only [l]) (Nat.cast_le.mpr le) (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Real.log_le_log hp rel))

theorem nested_cost (s : Schedule v) (p : Pins L) (c a : Fin 5) (m : ℕ)
    (pinned : ∀ i : KidAt v, ¬ pinOK p v (child i) a)
    (le : ∀ i : KidAt v, deg i ≤ m) :
    s.cost p c a ≤ (logCount (after p v a) - logCount (after p v c)) * m := by
  obtain ⟨start,stop,steps⟩ := s.step_data p c a
  have done : configurations (s.state p c a s.n) = configurations (after p v a) := by
    ext σ
    simp only [configurations,mem_filter,mem_univ,true_and,valid]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => by rw [stop i j hij]
  let f := fun i => logCount (s.state p c a i)
  calc
    _ ≤ ∑ i ∈ range s.n, (f (i+1) - f i) * (m : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hx,_⟩ := steps i (mem_range.mp hi)
      let j : KidAt v := ⟨s.site i,mem_filter.mpr ⟨hm,hx⟩⟩
      exact log_step (step_subset s p c a i (mem_range.mp hi) j rfl (pinned j)) (le j)
    _ = _ := by
      rw [← sum_mul,sum_range_sub]
      simp only [f,start,logCount,done]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.nested_cost
