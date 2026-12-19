module
public import EdgeArms
public import EdgePalRows
@[expose] public section
namespace PC000657.Edge.Private
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {i : Kid v} {g : Site v}

def choicesAt (A : Minimal v) (g h : Site v) : Finset (Fin 5) :=
  if h = g then {0} else (A h).val

abbrev Picks (A : Minimal v) (g : Site v) := ∀ h, ↥(choicesAt A g h)

def pool (p : Pins L) (g : Site v) (z : Site v → Fin 5) (j : Kid v) :=
  univ \ ((bansAt j).image (pinAt p j) ∪ ((hits j).erase g).image z)

theorem pool_size (p : Pins L) (hg : g ∈ own i) (z : Site v → Fin 5) (j : Kid v) :
    (if j = i then 3 else 2) ≤ (pool p g z j).card := by
  have hs := child_slots j
  change (bansAt j).card + branch v j = 3 at hs
  have he := card_le_card (erase_subset g (hits j))
  have b := card_image_le (f := pinAt p j) (s := bansAt j)
  have c := card_image_le (f := z) (s := (hits j).erase g)
  have a := card_union_le ((bansAt j).image (pinAt p j)) (((hits j).erase g).image z)
  rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have h := hits_size j
  split
  next e =>
    subst j
    have e := card_erase_of_mem (own_iff i g |>.mp hg).1
    have pos := card_pos.mpr (show (hits i).Nonempty from ⟨g,((own_iff i g).mp hg).1⟩)
    omega
  omega

theorem pool_iff (p : Pins L) (g : Site v) (z : Site v → Fin 5) (x : Word v) :
    (∀ j, x j ∈ pool p g z j) ↔
      childOK p v x ∧ ∀ h, h ≠ g → compatible v x h (z h) := by
  rw [childOK_iff]
  constructor
  · intro ok
    refine ⟨fun j => fun m => (mem_sdiff.mp (ok j)).2 (mem_union_left _ m),?_⟩
    intro h ne j adj eq
    apply (mem_sdiff.mp (ok j)).2
    exact mem_union_right _ (mem_image.mpr ⟨h,mem_erase.mpr
      ⟨ne,(hit_iff j h).mpr ((incident h j).mpr adj)⟩,eq⟩)
  rintro ⟨pins,rest⟩ j
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro m
  rcases mem_union.mp m with a|a
  · exact pins j a
  obtain ⟨h,hh,eq⟩ := mem_image.mp a
  obtain ⟨ne,adj⟩ := mem_erase.mp hh
  exact rest h ne j ((incident h j).mp ((hit_iff j h).mp adj)) eq

def pickTerm (A : Minimal v) (g : Site v) (x : Word v) (h : Site v)
    (a : ↥(choicesAt A g h)) : ℝ :=
  if h = g then factor v x g (A g).val else if compatible v x h a.val then 1 else 0

theorem pick_sum (A : Minimal v) (g : Site v) (x : Word v) (h : Site v) :
    factor v x h (A h).val = ∑ a, pickTerm A g x h a := by
  by_cases eq : h = g
  · subst h
    simp only [pickTerm,ite_true,sum_const,card_univ,Fintype.card_coe]
    simp [choicesAt]
  simp only [pickTerm,eq,ite_false]
  refine Eq.trans ?_ (sum_attach (choicesAt A g h)
    (fun a => if compatible v x h a then (1:ℝ) else 0)).symm
  simp [choicesAt,eq,factor]

theorem pick_product (A : Minimal v) (hg : g ∈ own i) (x : Word v) (z : Picks A g) :
    (∏ h, pickTerm A g x h (z h)) =
      if ∀ h, h ≠ g → compatible v x h (z h).val then unary (A g).val (x i) else 0 := by
  split
  next ok =>
    rw [prod_eq_single g]
    · simp [pickTerm,private_factor x i g hg]
    · intro h _ ne
      simp [pickTerm,ne,ok h ne]
    simp
  next no =>
    obtain ⟨h,hh⟩ := not_forall.mp no
    obtain ⟨ne,fail⟩ := not_imp.mp hh
    exact prod_eq_zero (mem_univ h) (by simp [pickTerm,ne,fail])

theorem split_tensor (p : Pins L) (hg : g ∈ own i) (A : Minimal v) (x : Word v) :
    localWeight p v A x = ∑ z : Picks A g,
      if ∀ j, x j ∈ pool p g (fun h => (z h).val) j then unary (A g).val (x i) else 0 := by
  unfold localWeight
  rw [prod_congr rfl (fun h _ => pick_sum A g x h),Fintype.prod_sum]
  by_cases ok : childOK p v x
  · rw [ite_eq_left ok]
    apply sum_congr rfl
    intro z _
    rw [pick_product A hg]
    simp only [pool_iff,ok,true_and]
  simp only [pool_iff,ok,false_and,ite_false,sum_const_zero]

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.split_tensor
