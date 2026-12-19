module
public import EdgeSharedArm
@[expose] public section
namespace PC000657.Edge.Shared
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L}

abbrev Row (p : Pins L) (j : Kid v) :=
  Σ r : FrozenRow p v, ∀ i, Choice p (minimalOf r) j i

def selected (a : Row p j) (i : Kid v) := (a.2 i).2.val

def scale (a : Row p j) :=
  weight p v a.1 * ∏ i, coef p (minimalOf a.1) j i (a.2 i)

def diags (A : Minimal v) (j : Kid v) (x : Word v) :=
  ∏ i ∈ wings j, diagonalWeight A i j (x i) (x j)

def data (a : Row p j) (x : Word v) :=
  (∏ i, if x i ∈ selected a i then (1:ℝ) else 0) * diags (minimalOf a.1) j x

theorem row_sum (p : Pins L) (star : Star j) (x : Word v) :
    ∑ a : Row p j, scale a * data a x = (wordCount p v x : ℝ) := by
  rw [← factorization p v x,Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  have split : localWeight p v (minimalOf r) x =
      (∏ i, armWeight p (minimalOf r) i (x i)) * diags (minimalOf r) j x := by
    rw [star_weight p _ _ star,← mul_prod_erase _ _ (mem_univ j)]
    simp only [wingWeight,diags,prod_mul_distrib,wings,mul_assoc]
  change _ = weight p v r * localWeight p v (minimalOf r) x
  rw [split]
  simp_rw [expand_arm p _ star]
  rw [Fintype.prod_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [scale,data,selected,prod_mul_distrib,mul_assoc]
  rfl

theorem diag_pos (A : Minimal v) (j : Kid v) (x : Word v) : 0 < diags A j x := by
  apply prod_pos
  intro i hi
  rcases diagonal_forms A i j ((wing_mem i j).mp hi) with ⟨_,e⟩|⟨_,T,ht,e⟩
  · rw [e]; exact one_pos
  rw [e,binary,Nat.cast_pos]
  have bound := card_le_card_sdiff_add_card (s := T) (t := {x i,x j})
  have le := card_insert_le (x i) ({x j} : Finset (Fin 5))
  rw [card_singleton] at le
  omega

theorem data_nonneg (a : Row p j) (x : Word v) : 0 ≤ data a x :=
  mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (diag_pos _ _ _).le

theorem data_total (a : Row p j) (q : Pins L) : 0 < rootTotal p q v (data a) := by
  obtain ⟨σ,hs⟩ := feasible p
  have hu : usable p q v (σ v) := Or.inl ((show valid p σ from (mem_filter.mp hs).2).2 v)
  have pick (i) : ∃ c ∈ selected a i, c ≠ σ v := by
    have h : (selected a i).card = sharedCount j i + 1 + 1 :=
      (mem_powersetCard.mp (a.2 i).2.property).2
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < (selected a i).card by omega)
    by_cases e : b = σ v
    · exact ⟨c,hc,by rw [← e]; exact ne.symm⟩
    exact ⟨b,hb,e⟩
  choose x hx hne using pick
  unfold rootTotal
  apply sum_pos'
  · intro c _
    exact ite_nonneg (sum_nonneg fun z _ => ite_nonneg (data_nonneg a z) le_rfl) le_rfl
  refine ⟨σ v,mem_univ _,?_⟩
  rw [ite_eq_left hu]
  apply sum_pos' (fun z _ => ite_nonneg (data_nonneg a z) le_rfl)
  refine ⟨x,mem_univ _,?_⟩
  rw [ite_eq_left (show avoids v (fun _ => σ v) x from hne)]
  simp only [data,hx,ite_true,prod_const_one,one_mul]
  exact diag_pos _ _ _

def index (p : Pins L) (j : Kid v) := (Fintype.equivFin (Row p j)).symm

def raw (p q : Pins L) (star : Star j) : Raw p q v (Fin (Fintype.card (Row p j))) where
  w n := scale (index p j n)
  f n := data (index p j n)
  coeff _ := mul_nonneg (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  pos _ := data_nonneg _
  total _ := data_total _ q
  decomp x := ((index p j).sum_comp (fun a => scale a * data a x)).trans (row_sum p star x)

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.raw
