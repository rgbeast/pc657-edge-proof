module
public import EdgeStar
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def bansAt (i : Kid v) := slots (L := L.erase v.val) ⟨_,childSub v i.property⟩ v.val

def pinAt (p : Pins L) (i : Kid v) :=
  atSlot (after p v 0) ⟨_,childSub v i.property⟩

def unary (A : Finset (Fin 5)) (a : Fin 5) : ℝ := ((A \ {a}).card : ℝ)
def binary (A : Finset (Fin 5)) (a b : Fin 5) : ℝ := ((A \ {a,b}).card : ℝ)

def pinWeight (p : Pins L) (i : Kid v) (a : Fin 5) :=
  ∏ z ∈ bansAt i, unary {pinAt p i z} a

theorem pin_product (p : Pins L) (x : Word v) :
    (∏ i, pinWeight p i (x i)) = if childOK p v x then (1 : ℝ) else 0 := by
  have ok : childOK p v x ↔ ∀ i, x i ∉ (bansAt i).image (pinAt p i) := childOK_iff p v x
  split
  next h =>
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro z hz
    have ne : pinAt p i z ≠ x i := fun e => (ok.mp h i) (mem_image.mpr ⟨z,hz,e⟩)
    have diff : ({pinAt p i z} \ {x i} : Finset (Fin 5)) = {pinAt p i z} := by
      ext c
      simp only [mem_sdiff,mem_singleton]
      exact ⟨And.left,fun eq => ⟨eq,eq.symm ▸ ne⟩⟩
    simp [unary,diff]
  next h =>
    rw [ok] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨z,hz,e⟩ := mem_image.mp (not_not.mp hi)
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero hz
    simp [unary,e]

theorem private_list (A : Minimal v) (i : Kid v) (g : Site v) (hg : g ∈ own i) :
    (A g).val.card = 2 := by
  have hp := (mem_filter.mp hg).2
  rw [(A g).property,arity,hp,card_singleton]

theorem shared_parents (i j : Kid v) (ne : i ≠ j) (g : Site v) (hg : g ∈ common i j) :
    parents v g = {i.val,j.val} := by
  have distinct : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  have sub : ({i.val,j.val} : Finset Vertex) ⊆ parents v g := by
    rw [common,mem_inter,hit_iff,hit_iff] at hg
    exact insert_subset hg.1 (singleton_subset_iff.mpr hg.2)
  exact (eq_of_subset_of_card_le sub (by rw [card_pair distinct]; exact arity_le g)).symm

theorem shared_list (A : Minimal v) (i j : Kid v) (ne : i ≠ j) (g : Site v)
    (hg : g ∈ common i j) : (A g).val.card = 3 := by
  rw [(A g).property,arity,shared_parents i j ne g hg,
    card_pair (fun e => ne (Subtype.ext e))]

theorem private_factor (x : Word v) (i : Kid v) (g : Site v) (hg : g ∈ own i)
    (A : Finset (Fin 5)) : factor v x g A = unary A (x i) := by
  have eq : (univ.filter fun k : Kid v => k.val ∈ parents v g) = {i} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,(mem_filter.mp hg).2,mem_singleton,Subtype.val_inj]
  rw [factor_eq,eq,image_singleton]
  rfl

theorem shared_factor (x : Word v) (i j : Kid v) (ne : i ≠ j) (g : Site v)
    (hg : g ∈ common i j) (A : Finset (Fin 5)) :
    factor v x g A = binary A (x i) (x j) := by
  have eq : (univ.filter fun k : Kid v => k.val ∈ parents v g) = {i,j} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,shared_parents i j ne g hg,
      mem_insert,mem_singleton,Subtype.val_inj]
  rw [factor_eq,eq,image_insert,image_singleton]
  rfl

def armWeight (p : Pins L) (A : Minimal v) (i : Kid v) (a : Fin 5) :=
  pinWeight p i a * ∏ g ∈ own i, unary (A g).val a

def diagonalWeight (A : Minimal v) (i j : Kid v) (a b : Fin 5) :=
  ∏ g ∈ common i j, binary (A g).val a b

def wingWeight (p : Pins L) (A : Minimal v) (i j : Kid v) (b a : Fin 5) :=
  armWeight p A i a * diagonalWeight A i j a b

theorem diagonal_forms (A : Minimal v) (i j : Kid v) (ne : i ≠ j) :
    (link v i j = 0 ∧ ∀ a b, diagonalWeight A i j a b = 1) ∨
    (link v i j = 1 ∧ ∃ T : Finset (Fin 5), T.card = 3 ∧
      ∀ a b, diagonalWeight A i j a b = binary T a b) := by
  have small : link v i j ≤ 1 := shared_le i j ne
  by_cases h : link v i j = 0
  · have eq := card_eq_zero.mp ((common_size i j).trans h)
    exact Or.inl ⟨h,fun a b => by simp [diagonalWeight,eq]⟩
  have e : link v i j = 1 := by omega
  obtain ⟨g,hg⟩ := card_eq_one.mp ((common_size i j).trans e)
  refine Or.inr ⟨e,(A g).val,shared_list A i j ne g (by rw [hg]; simp),?_⟩
  intro a b
  simp [diagonalWeight,hg]

theorem star_weight (p : Pins L) (A : Minimal v) (x : Word v) {j : Kid v} (star : Star j) :
    localWeight p v A x = armWeight p A j (x j) *
      ∏ i ∈ wings j, wingWeight p A i j (x j) (x i) := by
  have start : localWeight p v A x =
      (∏ i, pinWeight p i (x i)) * ∏ g, factor v x g (A g).val := by
    rw [pin_product]
    unfold localWeight
    split <;> simp
  have eq (i : Kid v) : (∏ g ∈ own i, factor v x g (A g).val) =
      ∏ g ∈ own i, unary (A g).val (x i) :=
    prod_congr rfl fun g h => private_factor x i g h _
  rw [start,← mul_prod_erase _ _ (mem_univ j),site_product star,eq j]
  change (pinWeight p j (x j) * ∏ i ∈ wings j, pinWeight p i (x i)) * _ = _
  rw [mul_mul_mul_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [eq i,← mul_assoc]
  unfold wingWeight diagonalWeight armWeight
  congr 1
  exact prod_congr rfl fun g h => shared_factor x i j ((wing_mem i j).mp hi) g h _

end
end PC000657.Edge
#print axioms PC000657.Edge.pin_product
#print axioms PC000657.Edge.diagonal_forms
#print axioms PC000657.Edge.star_weight
