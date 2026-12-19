module
public import EdgeDeviation
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

variable {y : exterior L} {p q : Pins L}

theorem nested_loss (e : AtEdge v y p q) (sub : configurations p ⊆ configurations q) :
    loss p q ≤ 1/2 := by
  rw [loss, inter_eq_left.mpr sub,max_eq_right (Nat.cast_le.mpr (card_le_card sub))]
  have pos : (0:ℝ) < (configurations q).card := by exact_mod_cast card_pos.mpr (feasible q)
  have r : ((configurations q).card : ℝ) ≤ 2 * (configurations p).card := by
    exact_mod_cast ratio_edge e.flip
  have h : 1/2 ≤ ((configurations p).card : ℝ) / (configurations q).card :=
    (le_div_iff₀ pos).mpr (by linarith)
  linarith

theorem other (s : Schedule v) (p : Pins L) (c a : Fin 5) (n : ℕ)
    (i : ↥(L.erase v.val)) (z : exterior (L.erase v.val)) (ne : z.val ≠ v.val) :
    s.state p c a n i z = after p v 0 i z := by
  unfold Schedule.state
  split <;> simp [after,ne]

def fee (p : Pins L) (a : Fin 5) (j : KidAt v) : ℝ :=
  (if pinOK p v (child j) a then (2/3 : ℝ) else 1/2) * deg j

theorem step_subset (s : Schedule v) (p : Pins L) (c a : Fin 5) (n : ℕ) (hn : n < s.n)
    (j : KidAt v) (hj : s.site n = j.val) (nok : ¬ pinOK p v (child j) a) :
    configurations (s.state p c a n) ⊆ configurations (s.state p c a (n+1)) := by
  obtain ⟨_,_,z,e⟩ := (s.step_data p c a).2.2 n hn
  have edge : AtEdge (child j) z (s.state p c a n) (s.state p c a (n+1)) := by
    simpa only [AtEdge,hj,child] using e
  intro σ hs
  have h : valid (s.state p c a n) σ := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_univ _,h.1,?_⟩
  intro w u adj
  by_cases eq : s.state p c a n w u = s.state p c a (n+1) w u
  · rw [← eq]; exact h.2 w u adj
  have we : w = child j := Subtype.ext (edge.2 w u adj eq).1
  subst w
  have uv : u.val = v.val := by
    by_contra ne
    exact eq ((other s p c a n _ u ne).trans (other s p c a (n+1) _ u ne).symm)
  have at1 : s.state p c a (n+1) (child j) = after p v a (child j) := by
    unfold Schedule.state
    exact ite_eq_left ⟨n,Nat.lt_succ_self _,hj⟩
  rw [at1,show after p v a (child j) u = a by simp [after,uv]]
  intro bad
  apply nok
  intro t ht nt
  have h' := h.2 (child j) t ht
  rwa [bad,other s p c a n _ t nt] at h'

theorem step_fee (s : Schedule v) (p : Pins L) (c a : Fin 5) (n : ℕ) (hn : n < s.n)
    (j : KidAt v) (hj : s.site n = j.val) (le : deg j ≤ 2) :
    loss (s.state p c a n) (s.state p c a (n+1)) * degree (L.erase v.val) (s.site n) ≤
      fee p a j := by
  obtain ⟨_,_,z,e⟩ := (s.step_data p c a).2.2 n hn
  have edge : AtEdge (child j) z (s.state p c a n) (s.state p c a (n+1)) := by
    simpa only [AtEdge,hj,child] using e
  rw [hj,fee]
  split
  · exact child_loss (v := child j) edge le
  rename_i nok
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply nested_loss edge
  exact step_subset s p c a n hn j hj nok

theorem cost_fee (le : ∀ j : KidAt v, deg j ≤ 2) (p : Pins L) (c a : Fin 5) :
    (canonical v).cost p c a ≤ ∑ j : KidAt v, fee p a j := by
  rw [Schedule.cost,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (Fintype.equivFin (KidAt v)).symm (fee p a)]
  apply sum_le_sum
  intro i _
  apply step_fee _ _ _ _ _ i.isLt _ _ (le _)
  change Fin (Fintype.card ↥(children v)) at i
  have hi : i.val < (children v).card := by simpa using i.isLt
  simp [canonical,hi]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.cost_fee
