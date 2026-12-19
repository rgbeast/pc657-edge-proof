module
public import EdgeSharedArm
@[expose] public section
namespace PC000657.Edge.Retain
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v}

abbrev Plan (v : L) := ∀ i : Kid v, ↥((own i).powerset)
variable (R : Plan v)

def rest (i : Kid v) := own i \ (R i).val

def order (j i : Kid v) := sharedCount j i + (R i).val.card + 1

def factorAt (A : Minimal v) (i : Kid v) (a : Fin 5) :=
  ∏ g ∈ (R i).val, unary (A g).val a

abbrev Picks (A : Minimal v) (i : Kid v) := ∀ g : ↥(rest R i), ↥(A g.val).val

def pool (p : Pins L) (A : Minimal v) (i : Kid v) (z : Picks R A i) :=
  univ \ ((bansAt i).image (pinAt p i) ∪ univ.image (fun g => (z g).val))

theorem pool_size (p : Pins L) (A : Minimal v) (star : Star j) (i : Kid v) (z : Picks R A i) :
    order R j i < (pool R p A i z).card := by
  have h := child_slots i
  change (bansAt i).card + branch v i = 3 at h
  have e := shared_count star i
  have sub := mem_powerset.mp (R i).property
  have card := card_sdiff_of_subset sub
  have le := card_le_card sub
  unfold order
  have b := card_image_le (f := pinAt p i) (s := bansAt i)
  have c := card_image_le (f := fun g => (z g).val) (s := univ)
  rw [card_univ,Fintype.card_coe] at c
  change _ ≤ (rest R i).card at c
  have size : (rest R i).card = (own i).card - (R i).val.card := card
  rw [size] at c
  have a := card_union_le ((bansAt i).image (pinAt p i)) (univ.image (fun g => (z g).val))
  rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem arm_sum (p : Pins L) (A : Minimal v) (i : Kid v) (a : Fin 5) :
    pinWeight p i a * (∏ g ∈ rest R i, unary (A g).val a) = ∑ z : Picks R A i, if a ∈ pool R p A i z then (1:ℝ) else 0 := by
  unfold pinWeight
  rw [← prod_attach (rest R i) (fun g => unary (A g).val a)]
  have pin (b : Fin 5) : unary {b} a = if b = a then 0 else 1 := by
    by_cases h : b = a
    · simp [h,unary]
    have no : a ∉ ({b} : Finset (Fin 5)) := by simp [Ne.symm h]
    simp [unary,h,Finset.sdiff_singleton_eq_erase,erase_eq_of_notMem no]
  simp_rw [pin]
  change _ * (∏ g : ↥(rest R i), unary (A g.val).val a) = _
  simp_rw [Shared.unary_sum]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases ok : a ∈ pool R p A i z
  · have h := (mem_sdiff.mp ok).2
    rw [ite_eq_left ok]
    have h1 (u) (hu : u ∈ bansAt i) : pinAt p i u ≠ a :=
      fun e => h (mem_union_left _ (mem_image.mpr ⟨u,hu,e⟩))
    have h2 (g) : (z g).val ≠ a :=
      fun e => h (mem_union_right _ (mem_image.mpr ⟨g,mem_univ _,e⟩))
    rw [prod_eq_one (fun u hu => ite_eq_right (h1 u hu)),one_mul]
    exact prod_eq_one fun g _ => ite_eq_right (h2 g)
  rw [ite_eq_right ok]
  have mem := of_not_not (fun no => ok (mem_sdiff.mpr ⟨mem_univ _,no⟩))
  rcases mem_union.mp mem with left|right
  · obtain ⟨u,hu,eq⟩ := mem_image.mp left
    exact mul_eq_zero_of_left (prod_eq_zero hu (by simp [eq])) _
  obtain ⟨g,hg,eq⟩ := mem_image.mp right
  exact mul_eq_zero_of_right _ (prod_eq_zero hg (by simp [eq]))

abbrev Choice (p : Pins L) (A : Minimal v) (j i : Kid v) :=
  Σ z : Picks R A i, ↥((pool R p A i z).powersetCard (order R j i + 1))

def coef (p : Pins L) (A : Minimal v) (j i : Kid v) (r : Choice R p A j i) :=
  Private.mult (pool R p A i r.1) (order R j i)

theorem expand_arm (p : Pins L) (A : Minimal v) (star : Star j) (i : Kid v) (a : Fin 5) :
    armWeight p A i a = ∑ r : Choice R p A j i,
      coef R p A j i r * ((if a ∈ r.2.val then 1 else 0) * factorAt R A i a) := by
  have sub := mem_powerset.mp (R i).property
  have split : armWeight p A i a = (pinWeight p i a *
      ∏ g ∈ rest R i, unary (A g).val a) * factorAt R A i a := by
    rw [armWeight,mul_assoc,rest,factorAt,prod_sdiff sub]
  rw [split,arm_sum,Fintype.sum_sigma,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [Private.expand _ _ (pool_size R p A star i z) a,sum_mul]
  exact sum_congr rfl fun r _ => mul_assoc _ _ _

theorem factor_pos (A : Minimal v) (i : Kid v) (a : Fin 5) : 0 < factorAt R A i a := by
  apply prod_pos
  intro g hg
  have h := private_list A i g (mem_powerset.mp (R i).property hg)
  have bound := card_le_card_sdiff_add_card (s := (A g).val) (t := {a})
  rw [card_singleton] at bound
  rw [unary,Nat.cast_pos]
  omega

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.expand_arm
#print axioms PC000657.Edge.Retain.factor_pos
