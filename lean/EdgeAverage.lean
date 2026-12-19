module
public import EdgeFixed
public import Mathlib.Data.Fintype.Perm
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey} {j : Pos c}

abbrev Orders (c : CaseKey) := Equiv.Perm (Pos c)

def switchColor (π : Orders c) (a : Fin 5) (n : ℕ) (i : Pos c) :=
  if (π.symm i).val < n then (0 : Fin 5) else a

namespace FixedTable
variable (T : FixedTable j)

def step (π : Orders c) (a : Fin 5) (n : ℕ) (u : ℝ) :=
  let F := switchColor π a n
  let G := switchColor π a (n+1)
  1 - 2*u*Real.sqrt (T.count (fun i x => x ≠ F i ∧ x ≠ G i) / T.total) +
    u^2 * max (T.count (fun i x => x ≠ F i) / T.total)
      (T.count (fun i x => x ≠ G i) / T.total)

def average (u : ℝ) (a : Fin 5) :=
  ∑ π : Orders c, (Fintype.card (Orders c) : ℝ)⁻¹ *
    ∑ t : Pos c, (c.deg (π t) : ℝ) * T.step π a t.val u

end FixedTable

def uniformOrders (c : CaseKey) : Mix (Fin (Fintype.card (Orders c))) where
  w _ := (Fintype.card (Orders c) : ℝ)⁻¹
  pos _ := by positivity
  norm := by
    have pos : (0 : ℝ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
    simp [ne_of_gt pos]

namespace Indexing
variable (I : Indexing v c)

def routeOrder (π : Orders c) : Schedule v where
  n := c.k
  site n := if h : n < c.k then (I.atPos (π ⟨n,h⟩)).val else v.val
  hit n h := by
    rw [dite_eq_left h]
    exact mem_filter.mp (I.atPos (π ⟨n,h⟩)).property
  covers x hx near := by
    let i : Kid v := ⟨x,mem_filter.mpr ⟨hx,near⟩⟩
    let t := π.symm (I.atPos.symm i)
    refine ⟨t.val,t.isLt,?_⟩
    rw [dite_eq_left t.isLt]
    change (I.atPos (π t)).val = x
    simp [t,i]

theorem route_site (π : Orders c) (t : Pos c) :
    (I.routeOrder π).site t.val = (I.atPos (π t)).val := by
  simp [routeOrder,t.isLt]

theorem switched (π : Orders c) (n : ℕ) (i : Pos c) :
    (∃ t < n, (I.routeOrder π).site t = (I.atPos i).val) ↔ (π.symm i).val < n := by
  constructor
  · rintro ⟨t,ht,eq⟩
    by_cases h : t < c.k
    · let k : Pos c := ⟨t,h⟩
      have e : π k = i := I.atPos.injective (Subtype.ext ((I.route_site π k).symm.trans eq))
      rw [← e,Equiv.symm_apply_apply]
      exact ht
    have := (π.symm i).isLt
    omega
  intro h
  exact ⟨_,h,by rw [I.route_site,Equiv.apply_symm_apply]⟩

theorem route_ban (π : Orders c) (n : ℕ) (i : Pos c) (a : Fin 5) :
    (I.routeOrder π).ban a 0 n (I.atPos i).val = switchColor π a n i := by
  simp only [Schedule.ban,switchColor,I.switched]

variable (T : ArmTable (I.atPos I.mid))

theorem fixed_step (π : Orders c) (a : Fin 5) (n : ℕ) (u : ℝ) :
    (I.fixed T).step π a n u = T.step c.mask (I.routeOrder π) a n u := by
  simp only [FixedTable.step,ArmTable.step,← I.fixed_count T,I.fixed_total,I.route_ban]

def schedules (k : Fin (Fintype.card (Orders c))) :=
  I.routeOrder ((Fintype.equivFin (Orders c)).symm k)

theorem average_eq (a : Fin 5) (u : ℝ) :
    (I.fixed T).average u a = T.price c.mask (uniformOrders c) I.schedules u a := by
  unfold FixedTable.average ArmTable.price Mix.E
  apply Fintype.sum_equiv (Fintype.equivFin (Orders c))
  intro π
  simp only [uniformOrders,schedules,Equiv.symm_apply_apply]
  congr 1
  change _ = ∑ n ∈ range c.k, _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [I.fixed_step,I.route_site,← I.deg]

end Indexing
end
end PC000657.Edge
#print axioms PC000657.Edge.Indexing.average_eq
