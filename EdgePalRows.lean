module
public import EdgeFibers
public import EdgeFactors
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L}

theorem layer_count (p : Pins L) (v : L) (x : Word v) :
    wordCount p v x = ((layers p v).filter fun r => ∀ i, x i ∈ options p v r i).card := by
  apply card_bij (fun σ _ => outside v σ)
  · intro σ h
    obtain ⟨hs,rfl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ hs,fun i =>
      permitted (mem_filter.mpr ⟨hs,rfl⟩ : σ ∈ fixOutside p v (outside v σ)) i⟩
  · intro σ h τ t eq
    funext i
    by_cases a : i.val ∈ children v
    · exact congrFun ((mem_filter.mp h).2.trans (mem_filter.mp t).2.symm) ⟨_,a⟩
    simpa [outside,a] using congrFun eq i
  intro r h
  obtain ⟨hr,hx⟩ := mem_filter.mp h
  obtain ⟨b,e⟩ := mem_filter.mp (paint_mem hr x hx)
  refine ⟨paint v r x,mem_filter.mpr ⟨b,?_⟩,e⟩
  funext i
  simp [proj,paint,i.property]

abbrev PairSet := {A : Finset (Fin 5) // A.card = 2}
abbrev Family (v : L) := ↥(children v) → PairSet
def indicator (A : Family v) (x : Word v) : ℝ :=
  ∏ i, if x i ∈ (A i).val then 1 else 0

abbrev Pick (p : Pins L) (v : L) (r : RestMap v) :=
  ∀ i, ↥((options p v r i).powersetCard 2)

abbrev PalRow (p : Pins L) (v : L) := Σ r : ↥(layers p v), Pick p v r.val

def family (a : PalRow p v) : Family v :=
  fun i => ⟨(a.2 i).val,(mem_powersetCard.mp (a.2 i).property).2⟩

def factor2 (A : Finset (Fin 5)) := (((A.card-1).choose 1 : ℕ) : ℝ)⁻¹

theorem color_expand (A : Finset (Fin 5)) (h : 2 ≤ A.card) (x : Fin 5) :
    (if x ∈ A then (1:ℝ) else 0) =
    ∑ B : ↥(A.powersetCard 2), factor2 A * (if x ∈ B.val then 1 else 0) := by
  rw [← mul_sum]
  have e := expandList A 1 h (fun y => if y = x then (1:ℝ) else 0)
  simp only [sum_ite_eq',div_eq_inv_mul] at e
  rw [show (∑ B : ↥(A.powersetCard 2), if x ∈ B.val then (1:ℝ) else 0) =
    ∑ B ∈ A.powersetCard 2, if x ∈ B then (1:ℝ) else 0 from
    sum_attach _ (fun B => if x ∈ B then (1:ℝ) else 0)]
  exact e

def scale (p : Pins L) (v : L) (r : RestMap v) : ℝ :=
  ∏ i, factor2 (options p v r i)

theorem expand_layer (p : Pins L) (v : L) (r : ↥(layers p v)) (x : Word v) :
    (if ∀ i, x i ∈ options p v r.val i then (1:ℝ) else 0) =
    ∑ B : Pick p v r.val, scale p v r.val * indicator (family (p := p) (v := v) ⟨r,B⟩) x := by
  have eq : (if ∀ i, x i ∈ options p v r.val i then (1:ℝ) else 0) =
      ∏ i, if x i ∈ options p v r.val i then (1:ℝ) else 0 := by
    split
    next h => simp [h]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  rw [eq]
  simp_rw [color_expand _ (two p v r.val _) _]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem pal_decomp (p : Pins L) (v : L) (x : Word v) :
    ∑ a : PalRow p v, scale p v a.1.val * indicator (family a) x = (wordCount p v x : ℝ) := by
  rw [layer_count,Fintype.sum_sigma]
  simp_rw [← expand_layer]
  refine Eq.trans (sum_attach (layers p v) (fun r => if ∀ i, x i ∈ options p v r i then (1:ℝ) else 0)) ?_
  simp

theorem indicator_nonneg (A : Family v) (x : Word v) : 0 ≤ indicator A x :=
  prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem indicator_total (p q : Pins L) (v : L) (A : Family v) :
    0 < rootTotal p q v (indicator A) := by
  obtain ⟨σ,hs⟩ := feasible p
  have hu : usable p q v (σ v) := Or.inl ((show valid p σ from (mem_filter.mp hs).2).2 v)
  have pick (i : ↥(children v)) : ∃ c ∈ (A i).val, c ≠ σ v := by
    have h := (A i).property
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp h
    by_cases ha : a = σ v
    · exact ⟨b,by simp [eq],by rw [← ha]; exact ne.symm⟩
    exact ⟨a,by simp [eq],ha⟩
  choose x hx hne using pick
  unfold rootTotal
  apply sum_pos'
  · intro c _
    exact ite_nonneg (sum_nonneg fun z _ => ite_nonneg (indicator_nonneg A z) le_rfl) le_rfl
  refine ⟨σ v,mem_univ _,?_⟩
  rw [ite_eq_left hu]
  apply sum_pos' (fun z _ => ite_nonneg (indicator_nonneg A z) le_rfl)
  refine ⟨x,mem_univ _,?_⟩
  rw [ite_eq_left (show avoids v (fun _ => σ v) x from hne)]
  simp [indicator,hx]

def palIndex (p : Pins L) (v : L) := (Fintype.equivFin (PalRow p v)).symm

def palRaw (p q : Pins L) (v : L) :
    Raw p q v (Fin (Fintype.card (PalRow p v))) where
  w i := scale p v (palIndex p v i).1.val
  f i := indicator (family (palIndex p v i))
  coeff _ := prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  pos _ := indicator_nonneg _
  total _ := indicator_total p q v _
  decomp x := ((palIndex p v).sum_comp
    (fun a => scale p v a.1.val * indicator (family a) x)).trans (pal_decomp p v x)

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.palRaw
