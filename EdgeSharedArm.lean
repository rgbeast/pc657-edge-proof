module
public import EdgePrivateRows
public import EdgeTables
@[expose] public section
namespace PC000657.Edge.Shared
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v}

abbrev Picks (A : Minimal v) (i : Kid v) := ∀ g : ↥(own i), ↥(A g.val).val

def pool (p : Pins L) (A : Minimal v) (i : Kid v) (z : Picks A i) :=
  univ \ ((bansAt i).image (pinAt p i) ∪ univ.image (fun g => (z g).val))

theorem pool_size (p : Pins L) (A : Minimal v) (star : Star j) (i : Kid v) (z : Picks A i) :
    sharedCount j i + 1 < (pool p A i z).card := by
  have h := child_slots i
  change (bansAt i).card + branch v i = 3 at h
  have e := shared_count star i
  have b := card_image_le (f := pinAt p i) (s := bansAt i)
  have c := card_image_le (f := fun g => (z g).val) (s := univ)
  rw [card_univ,Fintype.card_coe] at c
  have a := card_union_le ((bansAt i).image (pinAt p i)) (univ.image (fun g => (z g).val))
  rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem unary_sum (S : Finset (Fin 5)) (a : Fin 5) :
    unary S a = ∑ b : ↥S, if b.val = a then (0:ℝ) else 1 := by
  rw [show (∑ b : ↥S, if b.val = a then (0:ℝ) else 1) =
      ∑ b ∈ S, if b = a then (0:ℝ) else 1 from sum_attach S (fun b => if b = a then (0:ℝ) else 1)]
  rw [show unary S a = ((S.filter (fun b => b ≠ a)).card : ℝ) by
    unfold unary
    congr 2
    ext
    simp]
  rw [← sum_boole]
  simp [Ne,ite_not]

theorem arm_sum (p : Pins L) (A : Minimal v) (i : Kid v) (a : Fin 5) :
    armWeight p A i a = ∑ z : Picks A i, if a ∈ pool p A i z then (1:ℝ) else 0 := by
  unfold armWeight pinWeight
  rw [← prod_attach (own i) (fun g => unary (A g).val a)]
  have pin (b : Fin 5) : unary {b} a = if b = a then 0 else 1 := by
    by_cases h : b = a
    · simp [h,unary]
    have no : a ∉ ({b} : Finset (Fin 5)) := by simp [Ne.symm h]
    simp [unary,h,Finset.sdiff_singleton_eq_erase,erase_eq_of_notMem no]
  simp_rw [pin]
  change _ * (∏ g : ↥(own i), unary (A g.val).val a) = _
  simp_rw [unary_sum]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases ok : a ∈ pool p A i z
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
  Σ z : Picks A i, ↥((pool p A i z).powersetCard (sharedCount j i + 1 + 1))

def coef (p : Pins L) (A : Minimal v) (j i : Kid v) (r : Choice p A j i) :=
  Private.mult (pool p A i r.1) (sharedCount j i + 1)

theorem expand_arm (p : Pins L) (A : Minimal v) (star : Star j) (i : Kid v) (a : Fin 5) :
    armWeight p A i a = ∑ r : Choice p A j i,
      coef p A j i r * (if a ∈ r.2.val then 1 else 0) := by
  rw [arm_sum,Fintype.sum_sigma]
  exact sum_congr rfl fun z _ => Private.expand _ _ (pool_size p A star i z) a

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.expand_arm
