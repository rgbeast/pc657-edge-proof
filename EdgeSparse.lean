module
public import EdgeLoss
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def outgoing (v : L) := ∑ x ∈ children v, degree (L.erase v.val) x

theorem canonical_sum (v : L) :
    ∑ i ∈ range (canonical v).n, degree (L.erase v.val) ((canonical v).site i) =
      outgoing v := by
  rw [← Fin.sum_univ_eq_sum_range,outgoing,← sum_coe_sort (children v)]
  apply Fintype.sum_equiv (Fintype.equivFin ↥(children v)).symm
  intro i
  change Fin (Fintype.card ↥(children v)) at i
  have hi : i.val < (children v).card := by simpa using i.isLt
  simp [canonical,hi]

theorem root_bound (e : AtEdge v y p q) (hk : 0 < (children v).card) :
    loss p q ≤ 8/11 := by
  have a := loss_degree e
  have b := slot_count v y e.1
  have hc : (children v).card ≤ 3 := by omega
  rcases show (children v).card = 1 ∨ (children v).card = 2 ∨ (children v).card = 3 by omega with k|k|k <;> norm_num [k] at a <;> linarith

theorem child_loss (e : AtEdge v y p q) (hk : degree L v.val ≤ 2) :
    loss p q * (degree L v.val : ℝ) ≤ (2/3) * degree L v.val := by
  have a := loss_degree e
  change (children v).card ≤ 2 at hk
  change loss p q * ((children v).card : ℝ) ≤ (2/3) * (children v).card
  rcases show (children v).card = 0 ∨ (children v).card = 1 ∨ (children v).card = 2 by omega with k|k|k <;> norm_num [k] at a ⊢ <;> linarith

theorem sparse_cost (hd : outgoing v ≤ 2) (p : Pins L) (a b : Fin 5) :
    (canonical v).cost p a b ≤ 4/3 := by
  let s := canonical v
  have steps := (s.step_data p a b).2.2
  calc
    _ ≤ ∑ i ∈ range s.n, (2/3 : ℝ) * degree (L.erase v.val) (s.site i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hx,z,hz⟩ := steps i (mem_range.mp hi)
      have mem : s.site i ∈ children v := mem_filter.mpr ⟨hm,hx⟩
      have le : degree (L.erase v.val) (s.site i) ≤ outgoing v :=
        single_le_sum (f := degree (L.erase v.val)) (fun _ _ => Nat.zero_le _) mem
      exact child_loss (v := ⟨_,hm⟩) (y := z) hz (le.trans hd)
    _ = (2/3 : ℝ) * outgoing v := by rw [← mul_sum,← Nat.cast_sum,canonical_sum]
    _ ≤ 4/3 := by linarith [show (outgoing v : ℝ) ≤ 2 by exact_mod_cast hd]

theorem sparse_budget (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (hd : outgoing v ≤ 2) : Budget p q v y := by
  by_cases hk : 0 < (children v).card
  · refine ⟨fun _ => 4/3,?_,?_⟩
    · intro a _ _
      obtain ⟨n,P,x,h₁,h₂,h₃,h₄⟩ := (canonical v).route p a (p v y)
      exact ⟨n,P,x,h₁,h₂,h₃,h₄.trans (sparse_cost hd p _ _)⟩
    rw [← sum_mul,lost_mass e ord]
    linarith [root_bound e hk]
  exact leaf_budget p q v y fun x hx => (hk (card_pos.mpr ⟨x,hx⟩)).elim

end
end PC000657.Edge
#print axioms PC000657.Edge.sparse_budget
