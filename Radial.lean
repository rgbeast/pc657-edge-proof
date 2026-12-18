module
public import Annuli
@[expose] public section
namespace PC000657.Strip
open Finset
variable {L U : Finset Vertex}

lemma sphere_cost (x : Vertex) (k d : ℕ) (hk : k ≤ d)
    (V : Finset Vertex) (hv : ∀ v ∈ V, latticeDistance x v = k) :
    V.card ≤ 4 * (d+1) := by
  let F (v : Vertex) := (decide (x.1 ≤ v.1),decide (x.2 ≤ v.2),(x.1-v.1).natAbs)
  have inj : Set.InjOn F ↑V := by
    intro u hu v hv' e
    have a := hv u hu
    have b := hv v hv'
    simp only [F, Prod.mk.injEq, decide_eq_decide] at e
    unfold latticeDistance at a b
    apply Prod.ext <;> omega
  have sub : V.image F ⊆ (univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ range (d+1)) := by
    intro u hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
    refine mk_mem_product (mem_univ _) (mk_mem_product (mem_univ _) (mem_range.mpr ?_))
    have a := hv v hv'
    unfold latticeDistance at a
    omega
  rw [← card_image_of_injOn inj]
  refine (card_le_card sub).trans ?_
  simp only [card_product,card_univ,Fintype.card_bool,card_range]
  omega

/-- Each entry in B allows an arbitrary number of exterior pins in one band. -/
theorem annular_decay {C c : ℝ} (weak : WeakMix C c) (hc : 0 ≤ C) (pos : 0 < c)
    (f : Vertex → ℕ) (lip : ∀ x z, f x ≤ f z + latticeDistance x z)
    (d r n : ℕ) (hr : 0 < r) (fit : 1 + 2*r*n ≤ d)
    (scale : C * (4 * (d+1 : ℝ)) ≤ Real.exp (c * r / 2))
    (B : Finset ℕ)
    (cover : ∀ i < n, ∀ z : exterior L, 1 + 2*r*i ≤ f z.val →
      f z.val < 1 + 2*r*i + 2*r → i ∈ B)
    (size : ∀ m, 0 < m → m < d → (level L f m).card ≤ 4 * (d+1))
    (h : U ⊆ L) (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (front : ∀ z : exterior L, 1 ≤ f z.val → s z = t z)
    (far : ∀ x ∈ U, d ≤ f x) :
    marginalTV h s t ≤ Real.exp (-(c * r / 2) * ((n - B.card : ℕ) : ℝ)) := by
  let take (i : ℕ) : ℕ := if i ∈ B then 0 else 1
  have bits (i) : take i = 0 ∨ take i = 1 := by unfold take; split <;> simp
  have clear (i) (hi : i < n) (e : take i = 1) (z : exterior L) :
      f z.val < 1 + 2*r*i ∨ 1 + 2*r*i + 2*r ≤ f z.val := by
    by_contra! bad
    simp [take,cover i hi z bad.1 bad.2] at e
  have cost (i) (hi : i < n) (_ : take i = 1) :
      C * ((level L f (1+2*r*i+r)).card : ℝ) * Real.exp (-c * r) ≤ Real.exp (-(c * r / 2)) := by
    have h1 := Nat.mul_le_mul_left (2*r) (show i+1 ≤ n by omega)
    rw [Nat.mul_succ] at h1
    have h2 := size (1+2*r*i+r) (by omega) (by omega)
    have h3 : ((level L f (1+2*r*i+r)).card : ℝ) ≤ 4 * (d+1 : ℝ) := by exact_mod_cast h2
    refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 hc).trans scale)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  refine (sweep weak hc (Real.exp_pos _).le f lip r hr n 1 h s t hs ht front
    (fun x hx => fit.trans (far x hx)) take bits clear cost).trans ?_
  have num : n - B.card ≤ ∑ i ∈ range n, take i := by
    have sub : range n \ B ⊆ range n := sdiff_subset
    have eq : ∑ i ∈ range n \ B, take i = (range n \ B).card := by
      calc
        _ = ∑ _i ∈ range n \ B, 1 := sum_congr rfl fun i hi => by
          simp [take,(mem_sdiff.mp hi).2]
        _ = _ := by simp
    have lower : n - B.card ≤ (range n \ B).card := by
      have : (range n).card ≤ (range n \ B).card + B.card := card_le_card_sdiff_add_card
      rw [card_range] at this
      omega
    rw [← eq] at lower
    exact lower.trans (sum_le_sum_of_subset sub)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr num) (neg_nonpos.mpr (by positivity))

/-- Either center the sweep at the defect, or approach a fixed observation. -/
def radial (x : Vertex) (d : ℕ) (inward : Bool) (u : Vertex) :=
  if inward then d - latticeDistance x u else latticeDistance x u

theorem sparse_annuli {C c : ℝ} (weak : WeakMix C c) (hc : 0 ≤ C) (pos : 0 < c)
    (x : Vertex) (inward : Bool) (d r n : ℕ) (hr : 0 < r) (fit : 1 + 2*r*n ≤ d)
    (scale : C * (4 * (d+1 : ℝ)) ≤ Real.exp (c * r / 2))
    (B : Finset ℕ) (cover : ∀ i < n, ∀ z : exterior L,
      1 + 2*r*i ≤ radial x d inward z.val →
      radial x d inward z.val < 1 + 2*r*i + 2*r → i ∈ B)
    (h : U ⊆ L) (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty)
    (front : ∀ z : exterior L, 1 ≤ radial x d inward z.val → s z = t z)
    (far : ∀ u ∈ U, d ≤ radial x d inward u)
    (enough : d ≤ 8*r*(n - B.card)) :
    marginalTV h s t ≤ Real.exp (-c * d / 16) := by
  have lip (u z) : radial x d inward u ≤ radial x d inward z + latticeDistance u z := by
    unfold radial latticeDistance
    split <;> omega
  have size (m : ℕ) (lo : 0 < m) (hi : m < d) :
      (level L (radial x d inward) m).card ≤ 4 * (d+1) := by
    refine sphere_cost x (if inward then d-m else m) d (by split <;> omega) _ ?_
    intro u hu
    have e := (mem_filter.mp hu).2
    unfold radial at e
    split at e <;> split <;> first | contradiction | omega
  refine (annular_decay weak hc pos _ lip d r n hr fit scale B cover size h s t hs ht front far).trans ?_
  rw [Real.exp_le_exp]
  have le : (d : ℝ) ≤ 8*r*((n-B.card : ℕ) : ℝ) := by exact_mod_cast enough
  linarith only [mul_le_mul_of_nonneg_left le pos.le]

end PC000657.Strip
#print axioms PC000657.Strip.annular_decay
#print axioms PC000657.Strip.sparse_annuli
