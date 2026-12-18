module
public import EdgeArity
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L}

def smallLists (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) :=
  (available p v r g).powersetCard (arity v g+1)

abbrev Selection (p : Pins L) (v : L) (r : Coloring (farSites v)) :=
  ∀ g : ↥(grand v), ↥(smallLists p v r g)

abbrev FrozenRow (p : Pins L) (v : L) :=
  Σ r : ↥(frozen p v), Selection p v r.val

def coeff (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) : ℝ :=
  (((available p v r g).card - 1).choose (arity v g) : ℝ)⁻¹

def factor (v : L) (x : Word v) (g : ↥(grand v)) (A : Finset (Fin 5)) : ℝ :=
  ((A.filter (compatible v x g)).card : ℝ)

theorem factor_sum (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v))
    (x : Word v) :
    ((choices p v x r g).card : ℝ) = ∑ A : ↥(smallLists p v r g),
      coeff p v r g * factor v x g A.val := by
  have h := expandList _ _ (available_card p v r g)
    (fun c => if compatible v x g c then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  rw [← mul_sum]
  unfold choices
  rw [h,div_eq_inv_mul]
  exact congrArg (fun t => coeff p v r g * t)
    (sum_attach (smallLists p v r g) (factor v x g)).symm

theorem factor_product (p : Pins L) (v : L) (r : Coloring (farSites v)) (x : Word v) :
    (∏ g, ((choices p v x r g).card : ℝ)) =
    ∑ A : Selection p v r, (∏ g, coeff p v r g) * ∏ g, factor v x g (A g).val := by
  simp only [factor_sum]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

def weight (p : Pins L) (v : L) (a : FrozenRow p v) : ℝ := ∏ g, coeff p v a.1.val g

def tensor (p : Pins L) (v : L) (a : FrozenRow p v) (x : Word v) : ℝ :=
  if childOK p v x then ∏ g, factor v x g (a.2 g).val else 0

theorem factorization (p : Pins L) (v : L) (x : Word v) :
    ∑ a : FrozenRow p v, weight p v a * tensor p v a x = (wordCount p v x : ℝ) := by
  rw [freeze,Nat.cast_sum,Fintype.sum_sigma]
  refine Eq.trans ?_ (sum_attach (frozen p v) _)
  apply sum_congr rfl
  intro r _
  by_cases ok : childOK p v x
  · simp only [weight,tensor,ok,ite_true,Nat.cast_prod]
    exact (factor_product p v r.val x).symm
  · simp [tensor,ok]

theorem tensor_nonneg (a : FrozenRow p v) (x : Word v) : 0 ≤ tensor p v a x := by
  unfold tensor
  split
  · exact prod_nonneg fun _ _ => Nat.cast_nonneg _
  exact le_rfl

theorem tensor_pos (a : FrozenRow p v) (x : Word v) (ok : childOK p v x) :
    0 < tensor p v a x := by
  rw [tensor,ite_eq_left ok]
  apply prod_pos
  intro g _
  have eq := (mem_powersetCard.mp (a.2 g).property).2
  exact Nat.cast_pos.mpr (compatible_pos x g _ (by rw [eq]; omega))

/-- A single feasible extension provides a child word that is positive in
every row because each list has one more color than its number of parents. -/
theorem tensor_total (p q : Pins L) (v : L) (a : FrozenRow p v) :
    0 < rootTotal p q v (tensor p v a) := by
  obtain ⟨σ,hs⟩ := feasible p
  have hv : valid p σ := (mem_filter.mp hs).2
  let r := proj (erase_subset v.val L) σ
  have hr : r ∈ configurations (after p v (σ v)) :=
    mem_filter.mpr ⟨mem_univ _,remove p v σ hv⟩
  rw [reban p v (fun _ => σ v) _ (fun _ _ => rfl)] at hr
  obtain ⟨hb,ha⟩ := mem_filter.mp hr
  have hu : usable p q v (σ v) := Or.inl (hv.2 v)
  unfold rootTotal
  apply sum_pos'
  · intro c _
    exact ite_nonneg (sum_nonneg fun x _ => ite_nonneg (tensor_nonneg a x) le_rfl) le_rfl
  refine ⟨σ v,mem_univ _,?_⟩
  rw [ite_eq_left hu]
  apply sum_pos' (fun x _ => ite_nonneg (tensor_nonneg a x) le_rfl)
  refine ⟨proj (childSub v) r,mem_univ _,?_⟩
  rw [ite_eq_left ha]
  exact tensor_pos a _ ((base_iff p v r).mp hb).1

def rowIndex (p : Pins L) (v : L) :=
  (Fintype.equivFin (FrozenRow p v)).symm

def rawRows (p q : Pins L) (v : L) :
    Raw p q v (Fin (Fintype.card (FrozenRow p v))) where
  w i := weight p v (rowIndex p v i)
  f i := tensor p v (rowIndex p v i)
  coeff _ := prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  pos _ := tensor_nonneg _
  total _ := tensor_total p q v _
  decomp x := ((rowIndex p v).sum_comp
    (fun a => weight p v a * tensor p v a x)).trans (factorization p v x)

def actualMix {y : exterior L} (e : AtEdge v y p q) :=
  (rawRows p q v).toMix e

theorem actual_entry {y : exterior L} (e : AtEdge v y p q)
    (x : Word v) (i : Fin (Fintype.card (FrozenRow p v))) :
    (actualMix e).f x i = tensor p v (rowIndex p v i) x /
      rootTotal p q v (tensor p v (rowIndex p v i)) := rfl

end
end PC000657.Edge
#print axioms PC000657.Edge.factorization
#print axioms PC000657.Edge.actualMix
