module
public import EdgeCoupling
public import Repair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace PC000657.Edge
open Finset Strip
noncomputable section
variable {L U : Finset Vertex}

abbrev Pins (L : Finset Vertex) := L → exterior L → Fin 5

def valid (p : Pins L) (σ : Coloring L) : Prop :=
  (∀ i j : L, latticeDistance i.val j.val = 1 → σ i ≠ σ j) ∧
  (∀ (i : L) (j : exterior L), latticeDistance i.val j.val = 1 → σ i ≠ p i j)

def configurations (p : Pins L) : Finset (Coloring L) := by
  classical
  exact univ.filter (valid p)

def law (h : U ⊆ L) (p : Pins L) (η : Coloring U) : ℝ := by
  classical
  exact ((configurations p).filter (fun σ => proj h σ = η)).card / ((configurations p).card : ℝ)

theorem official (s : Coloring (exterior L)) (hs : (extensions s).Nonempty) :
    configurations (fun _ : L => s) = extensions s := by
  classical
  ext σ
  simp only [configurations, mem_filter, mem_univ, true_and, mem_extensions_iff]
  constructor
  · rintro ⟨hi,he⟩ i j hij
    unfold extendColoring
    split <;> split
    · exact hi _ _ hij
    · exact he _ _ hij
    · exact (he _ _ (rev hij)).symm
    · obtain ⟨τ,hτ⟩ := hs
      have h := (mem_extensions_iff s τ).mp hτ i j hij
      unfold extendColoring at h
      split at h <;> first | contradiction | exact h
  · intro h
    constructor
    · intro i j hij
      simpa [extendColoring,i.property,j.property] using
        h ⟨i.val,Or.inl i.property⟩ ⟨j.val,Or.inl j.property⟩ hij
    · intro i j hij
      simpa [extendColoring,i.property,j.property.1] using
        h ⟨i.val,Or.inl i.property⟩ ⟨j.val,Or.inr j.property⟩ hij

theorem law_eq (h : U ⊆ L) (s : Coloring (exterior L)) (hs : (extensions s).Nonempty) :
    law h (fun _ => s) = marginalMass h s := by
  classical
  funext η
  unfold law
  rw [official s hs]
  rfl

theorem total (h : U ⊆ L) (p : Pins L) : ∑ η, law h p η ≤ 1 := by
  classical
  simp only [law, ← sum_div, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ, filter_true]
  exact div_self_le_one _

theorem unit (h : U ⊆ L) (p q : Pins L) : dist (law h p) (law h q) ≤ 1 := by
  have nn (r : Pins L) (η : Coloring U) : 0 ≤ law h r η :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht := sum_le_sum (s := univ) fun η _ =>
    (abs_sub (law h p η) (law h q η)).trans (by
      rw [abs_of_nonneg (nn p η), abs_of_nonneg (nn q η)] :
      |law h p η| + |law h q η| ≤ law h p η + law h q η)
  rw [sum_add_distrib] at ht
  unfold dist
  linarith only [ht,total h p,total h q]

def One (v : Vertex) (p q : Pins L) : Prop :=
  ∃ y : exterior L, latticeDistance v y.val = 1 ∧
    ∀ (x : L) (z : exterior L), latticeDistance x.val z.val = 1 →
      p x z ≠ q x z → x.val = v ∧ z = y

/-- Local hypothesis supplied by the two-generation argument in the manuscript. -/
def TwoStep : Prop :=
  ∀ {L U : Finset Vertex} (h : U ⊆ L) (v : Vertex) (_ : v ∈ L) (p q : Pins L),
    One v p q → (∀ x ∈ U, 2 ≤ latticeDistance v x) → ∀ K : ℝ, 0 ≤ K →
    (∀ {M : Finset Vertex} (sub : U ⊆ M), M ⊆ L → ∀ w ∈ M,
        latticeDistance v w = 2 → ∀ a b : Pins M, One w a b →
        dist (law sub a) (law sub b) ≤ K) →
    dist (law h p) (law h q) ≤ 124/125*K

theorem decay (step : TwoStep) (n : ℕ) (h : U ⊆ L) (v : Vertex) (hv : v ∈ L)
    (p q : Pins L) (hp : One v p q) (far : ∀ x ∈ U, 2*n ≤ latticeDistance v x) :
    dist (law h p) (law h q) ≤ (124/125 : ℝ)^n := by
  induction n generalizing L v with
  | zero => simpa using unit h p q
  | succ n ih =>
    rw [pow_succ']
    refine step h v hv p q hp (fun x hx => by have := far x hx; omega) _ (by positivity) ?_
    intro M sub _ w hw hw' a b hab
    apply ih sub w hw a b hab
    intro x hx
    have := far x hx
    unfold latticeDistance at *
    omega


theorem same (h : U ⊆ L) (p q : Pins L)
    (agree : ∀ i j, latticeDistance i.val j.val = 1 → p i j = q i j) :
    law h p = law h q := by
  classical
  have eq : configurations p = configurations q := by
    ext σ
    simp only [configurations, mem_filter, mem_univ, true_and, valid]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => by rw [agree i j hij]
  unfold law
  rw [eq]

theorem exteriorDecay (step : TwoStep) (h : U ⊆ L)
    (s t : Coloring (exterior L)) (y : exterior L)
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (agree : ∀ z, z ≠ y → s z = t z)
    (n : ℕ) (far : ∀ x ∈ U, 2*n+1 ≤ latticeDistance y.val x) :
    marginalTV h s t ≤ 4*(124/125 : ℝ)^n := by
  classical
  let T := L ∩ neighbors y.val
  let mix (S : Finset Vertex) : Pins L := fun i => if i.val ∈ S then t else s
  have beginLaw : law h (mix ∅) = marginalMass h s := by simpa [mix] using law_eq h s hs
  have endLaw : law h (mix T) = marginalMass h t := by
    rw [← law_eq h t ht]
    apply same
    intro i j hij
    unfold mix
    split
    · rfl
    · rename_i hn
      refine agree j (fun eq => hn ?_)
      subst j
      exact mem_inter.mpr ⟨i.property, nearby (rev hij)⟩
  have chain (S : Finset Vertex) (sub : S ⊆ T) :
      dist (law h (mix ∅)) (law h (mix S)) ≤ S.card*(124/125 : ℝ)^n := by
    induction S using Finset.induction_on with
    | empty => simp [dist]
    | @insert v S hv ih =>
      obtain ⟨hl,hn⟩ := mem_inter.mp (sub (mem_insert_self v S))
      have hy : latticeDistance v y.val = 1 := by
        simp only [neighbors, mem_insert, mem_singleton, Prod.ext_iff] at hn
        unfold latticeDistance
        omega
      have one : One v (mix S) (mix (insert v S)) := by
        refine ⟨y,hy,?_⟩
        intro i j _ ne
        have eq : i.val = v := by
          by_contra no
          apply ne
          simp [mix,no]
        refine ⟨eq,?_⟩
        by_contra no
        apply ne
        simp [mix,eq,hv,agree j no]
      have last := decay step n h v hl _ _ one (fun x hx => by
        have := far x hx
        unfold latticeDistance at *
        omega)
      rw [card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (triangle _ (law h (mix S)) _).trans
        (add_le_add (ih ((subset_insert _ _).trans sub)) last)
  have bound : T.card ≤ 4 := by
    refine (card_le_card (inter_subset_right : T ⊆ neighbors y.val)).trans ?_
    unfold neighbors
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  have result := chain T (Subset.refl _)
  rw [beginLaw,endLaw] at result
  exact result.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity))


/-- Passage from the local comparison to the official joint estimate. -/
theorem joint_of_twoStep (step : TwoStep) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  intro L U h hne s t y hs ht _ ha
  let d := distanceTo y.val hne
  let n := (d-1)/2
  have far : ∀ x ∈ U, 2*n+1 ≤ latticeDistance y.val x := by
    intro x hx
    have le : d ≤ latticeDistance y.val x := min'_le _ _ (mem_image_of_mem _ hx)
    have pos : 0 < latticeDistance y.val x := by
      have ne : y.val ≠ x := fun eq => y.property.1 (eq.symm ▸ h hx)
      rw [Ne, Prod.ext_iff] at ne
      unfold latticeDistance
      omega
    unfold n
    omega
  have hd : (d : ℝ) ≤ 2*(n:ℝ)+2 := by
    exact_mod_cast (show d ≤ 2*n+2 by unfold n; omega)
  let c := Real.log (125/124)/2
  have cp : 0 < c := half_pos (Real.log_pos (by norm_num))
  have factor : Real.exp (-2*c) = 124/125 := by
    rw [show -2*c = -Real.log (125/124) by unfold c; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have geom : (124/125 : ℝ) ^ n ≤ Real.exp (2*c)*Real.exp (-c*d) := by
    rw [← factor, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd cp.le]
  have const : 4 * Real.exp (2*c) ≤ 4/(124/125)*(U.card : ℝ) := by
    have hc : (1 : ℝ) ≤ U.card := by exact_mod_cast (card_pos.mpr hne)
    rw [show 2*c = Real.log (125/124) by unfold c; ring, Real.exp_log (by norm_num)]
    linarith
  refine (exteriorDecay step h s t y hs ht ha n far).trans ?_
  refine (mul_le_mul_of_nonneg_left geom (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right const (Real.exp_pos _).le

theorem conditional (step : TwoStep) : ∃ C c, 0 < C ∧ 0 < c ∧ Joint C c :=
  ⟨_,_,by norm_num,half_pos (Real.log_pos (by norm_num)),joint_of_twoStep step⟩
end
end PC000657.Edge
#print axioms PC000657.Edge.exteriorDecay
#print axioms PC000657.Edge.conditional
