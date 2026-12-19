module
public import EdgeRetainArm
public import EdgeSharedRows
@[expose] public section
namespace PC000657.Edge.Retain
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L}

variable (R : Plan v)

abbrev Row (p : Pins L) (j : Kid v) :=
  Σ r : FrozenRow p v, ∀ i, Choice R p (minimalOf r) j i

def selected (a : Row R p j) (i : Kid v) := (a.2 i).2.val

def scale (a : Row R p j) :=
  weight p v a.1 * ∏ i, coef R p (minimalOf a.1) j i (a.2 i)

def data (a : Row R p j) (x : Word v) :=
  (∏ i, (if x i ∈ selected R a i then (1:ℝ) else 0) * factorAt R (minimalOf a.1) i (x i)) * Shared.diags (minimalOf a.1) j x

theorem row_sum (p : Pins L) (star : Star j) (x : Word v) :
    ∑ a : Row R p j, scale R a * data R a x = (wordCount p v x : ℝ) := by
  rw [← factorization p v x,Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  have split : localWeight p v (minimalOf r) x =
      (∏ i, armWeight p (minimalOf r) i (x i)) * Shared.diags (minimalOf r) j x := by
    rw [star_weight p _ _ star,← mul_prod_erase _ _ (mem_univ j)]
    simp only [wingWeight,Shared.diags,prod_mul_distrib,wings,mul_assoc]
  change _ = weight p v r * localWeight p v (minimalOf r) x
  rw [split]
  simp_rw [expand_arm R p _ star]
  rw [Fintype.prod_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [scale,data,selected,prod_mul_distrib,mul_assoc]
  rfl

theorem data_nonneg (a : Row R p j) (x : Word v) : 0 ≤ data R a x :=
  mul_nonneg (prod_nonneg fun _ _ => mul_nonneg (ite_nonneg zero_le_one le_rfl) (factor_pos R _ _ _).le) (Shared.diag_pos _ _ _).le

theorem data_total (a : Row R p j) (q : Pins L) : 0 < rootTotal p q v (data R a) := by
  obtain ⟨σ,hs⟩ := feasible p
  have hu : usable p q v (σ v) := Or.inl ((show valid p σ from (mem_filter.mp hs).2).2 v)
  have pick (i) : ∃ c ∈ selected R a i, c ≠ σ v := by
    have h : (selected R a i).card = order R j i + 1 :=
      (mem_powersetCard.mp (a.2 i).2.property).2
    unfold order at h
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < (selected R a i).card by omega)
    by_cases e : b = σ v
    · exact ⟨c,hc,by rw [← e]; exact ne.symm⟩
    exact ⟨b,hb,e⟩
  choose x hx hne using pick
  unfold rootTotal
  apply sum_pos'
  · intro c _
    exact ite_nonneg (sum_nonneg fun z _ => ite_nonneg (data_nonneg R a z) le_rfl) le_rfl
  refine ⟨σ v,mem_univ _,?_⟩
  rw [ite_eq_left hu]
  apply sum_pos' (fun z _ => ite_nonneg (data_nonneg R a z) le_rfl)
  refine ⟨x,mem_univ _,?_⟩
  rw [ite_eq_left (show avoids v (fun _ => σ v) x from hne)]
  simp only [data,hx,ite_true,one_mul]
  exact mul_pos (prod_pos fun _ _ => factor_pos _ _ _ _) (Shared.diag_pos _ _ _)

def index (p : Pins L) (j : Kid v) := (Fintype.equivFin (Row R p j)).symm

def raw (p q : Pins L) (star : Star j) : Raw p q v (Fin (Fintype.card (Row R p j))) where
  w n := scale R (index R p j n)
  f n := data R (index R p j n)
  coeff _ := mul_nonneg (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  pos _ := data_nonneg R _
  total _ := data_total R _ q
  decomp x := ((index R p j).sum_comp (fun a => scale R a * data R a x)).trans (row_sum R p star x)

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.raw
