module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

namespace PC000657

abbrev Vertex := ℤ × ℤ
abbrev Coloring (α : Type) := α → Fin 5

/-- The number of nearest-neighbor steps in a shortest square-lattice path. -/
def latticeDistance (x y : Vertex) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- The neighboring exterior vertices of a finite region. -/
def exterior (Λ : Finset Vertex) : Set Vertex :=
  {y | y ∉ Λ ∧ ∃ x ∈ Λ, latticeDistance x y = 1}

def extendColoring {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ)
    (x : ↥((Λ : Set Vertex) ∪ exterior Λ)) : Fin 5 :=
  if h : x.val ∈ Λ then σ ⟨x.val, h⟩
  else τ ⟨x.val, x.property.resolve_left h⟩

def ProperExtension {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ) : Prop :=
  ∀ x y : ↥((Λ : Set Vertex) ∪ exterior Λ),
    latticeDistance x.val y.val = 1 → extendColoring τ σ x ≠ extendColoring τ σ y

noncomputable def extensions {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) :
    Finset (Coloring Λ) := by
  classical
  exact Finset.univ.filter (ProperExtension τ)

theorem mem_extensions_iff {Λ : Finset Vertex} (τ : Coloring (exterior Λ)) (σ : Coloring Λ) :
    σ ∈ extensions τ ↔ ProperExtension τ σ := by
  classical
  simp [extensions]

/-- The mass of an assignment on `U` under the uniform law on proper extensions. -/
noncomputable def marginalMass {Λ U : Finset Vertex} (hU : U ⊆ Λ)
    (τ : Coloring (exterior Λ)) (η : Coloring U) : ℝ := by
  classical
  let agreeing := (extensions τ).filter (fun σ => Finset.restrict₂ (π := fun _ => Fin 5) hU σ = η)
  exact (agreeing.card : ℝ) / ((extensions τ).card : ℝ)

noncomputable def marginalTV {Λ U : Finset Vertex} (hU : U ⊆ Λ)
    (τ τ' : Coloring (exterior Λ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ η : Coloring U, |marginalMass hU τ η - marginalMass hU τ' η|

def distanceTo (y : Vertex) {U : Finset Vertex} (hne : U.Nonempty) : ℕ :=
  (U.image (latticeDistance y)).min' (hne.image _)

open Finset
variable {Λ U W : Finset Vertex}

abbrev proj (h : U ⊆ Λ) (σ : Coloring Λ) : Coloring U :=
  Finset.restrict₂ (π := fun _ => Fin 5) h σ

abbrev scope (Λ : Finset Vertex) := ↥((Λ : Set Vertex) ∪ exterior Λ)

lemma smallerScope (h : W ⊆ Λ) {x : Vertex}
    (hx : x ∈ (W : Set Vertex) ∪ exterior W) :
    x ∈ (Λ : Set Vertex) ∪ exterior Λ := by
  by_cases a : x ∈ Λ
  · exact Or.inl a
  obtain ⟨_, v, hv, he⟩ := hx.resolve_left (fun b => a (h b))
  exact Or.inr ⟨a, v, h hv, he⟩

/-- Boundary on the residual region after observing an assignment on U. -/
def pin (τ : Coloring (exterior Λ)) (η : Coloring U) :
    Coloring (exterior (Λ \ U)) := fun x =>
  if h : x.val ∈ U then η ⟨_, h⟩ else
    τ ⟨_, (smallerScope (sdiff_subset : Λ \ U ⊆ Λ) (Or.inr x.property)).resolve_left
      (fun hx => x.property.1 (mem_sdiff.mpr ⟨hx, h⟩))⟩

def liftSite (x : scope (Λ \ U)) : scope Λ :=
  ⟨x.val, smallerScope sdiff_subset x.property⟩

lemma extend_proj (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (σ : Coloring Λ)
    (x : scope (Λ \ U)) :
    extendColoring (pin τ (proj h σ)) (proj sdiff_subset σ) x =
    extendColoring τ σ (liftSite x) := by
  unfold extendColoring pin liftSite
  by_cases hx : x.val ∈ Λ
  · by_cases hu : x.val ∈ U
    · simp [hx, hu, proj, restrict₂]
    · simp [hx, hu, proj, restrict₂]
  · have hu : x.val ∉ U := fun b => hx (h b)
    simp [hx, hu]

lemma project_valid (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (σ : Coloring Λ)
    (hs : σ ∈ extensions τ) (η : Coloring U) (he : proj h σ = η) :
    proj sdiff_subset σ ∈ extensions (pin τ η) := by
  subst η
  rw [mem_extensions_iff] at hs ⊢
  intro x y e
  rw [extend_proj, extend_proj]
  exact hs _ _ e

def glue (σ : Coloring Λ) (r : Coloring (Λ \ U : Finset Vertex)) : Coloring Λ :=
  fun x => if hx : x.val ∈ Λ \ U then r ⟨_, hx⟩ else σ x

@[simp] lemma proj_glue (h : U ⊆ Λ) (σ : Coloring Λ) (r : Coloring (Λ \ U : Finset Vertex)) :
    proj h (glue σ r) = proj h σ := by
  funext x
  simp [proj, restrict₂, glue, x.property]

@[simp] lemma residual_glue (σ : Coloring Λ) (r : Coloring (Λ \ U : Finset Vertex)) :
    proj (sdiff_subset : Λ \ U ⊆ Λ) (glue σ r) = r := by
  funext x
  simp [proj, restrict₂, glue, x.property]

lemma unchanged (τ : Coloring (exterior Λ)) (σ : Coloring Λ) (r : Coloring (Λ \ U : Finset Vertex))
    (x : scope Λ) (hx : x.val ∉ Λ \ U) :
    extendColoring τ (glue σ r) x = extendColoring τ σ x := by
  unfold extendColoring
  split <;> simp [glue, hx]

lemma glue_valid (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (σ : Coloring Λ)
    (hs : σ ∈ extensions τ) (r : Coloring (Λ \ U : Finset Vertex))
    (hr : r ∈ extensions (pin τ (proj h σ))) : glue σ r ∈ extensions τ := by
  rw [mem_extensions_iff] at hs hr ⊢
  have eqn (x : scope Λ) (hx : x.val ∈ (↑(Λ \ U) : Set Vertex) ∪ exterior (Λ \ U)) :
      extendColoring (pin τ (proj h σ)) r ⟨x.val, hx⟩ =
        extendColoring τ (glue σ r) x := by
    have e := extend_proj h τ (glue σ r) ⟨x.val, hx⟩
    rw [proj_glue, residual_glue] at e
    exact e
  intro x y e
  by_cases hx : x.val ∈ Λ \ U
  · have hy : y.val ∈ (↑(Λ \ U) : Set Vertex) ∪ exterior (Λ \ U) := by
      by_cases b : y.val ∈ Λ \ U
      · exact Or.inl b
      exact Or.inr ⟨b, x.val, hx, e⟩
    rw [← eqn x (Or.inl hx), ← eqn y hy]
    exact hr _ _ e
  by_cases hy : y.val ∈ Λ \ U
  · have es : latticeDistance y.val x.val = 1 := by
      unfold latticeDistance at *
      omega
    rw [← eqn x (Or.inr ⟨hx, y.val, hy, es⟩), ← eqn y (Or.inl hy)]
    exact hr _ _ e
  rw [unchanged _ _ _ _ hx, unchanged _ _ _ _ hy]
  exact hs _ _ e

noncomputable def fiber (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U) :=
  (extensions τ).filter fun σ => proj h σ = η

/-- Count the fiber with any additional event on the residual coloring. -/
lemma fiber_card (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U)
    (hn : (fiber h τ η).Nonempty) (P : Coloring (Λ \ U : Finset Vertex) → Prop)
    [DecidablePred P] :
    ((fiber h τ η).filter fun σ => P (proj sdiff_subset σ)).card =
      ((extensions (pin τ η)).filter P).card := by
  obtain ⟨σ, hs⟩ := hn
  obtain ⟨hs0, he⟩ := mem_filter.mp hs
  change proj h σ = η at he
  subst η
  apply card_bij (fun a _ => proj sdiff_subset a)
  · intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨project_valid h τ a ha _ he, hp⟩
  · intro a ha b hb e
    have eq : proj h a = proj h b :=
      (mem_filter.mp (mem_filter.mp ha).1).2.trans (mem_filter.mp (mem_filter.mp hb).1).2.symm
    funext x
    by_cases hx : x.val ∈ U
    · exact congrFun eq ⟨_, hx⟩
    exact congrFun e ⟨_, mem_sdiff.mpr ⟨x.property, hx⟩⟩
  · intro b hb
    obtain ⟨hb, hp⟩ := mem_filter.mp hb
    refine ⟨glue σ b, mem_filter.mpr ⟨mem_filter.mpr ⟨glue_valid h τ σ hs0 b hb,
      proj_glue h σ b⟩, ?_⟩, residual_glue σ b⟩
    rwa [residual_glue]

lemma pin_ne (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U)
    (hn : (fiber h τ η).Nonempty) : (extensions (pin τ η)).Nonempty := by
  obtain ⟨σ, hs⟩ := hn
  obtain ⟨hs0, he⟩ := mem_filter.mp hs
  exact ⟨_, project_valid h τ σ hs0 η he⟩
lemma mass_eq (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U) :
    marginalMass h τ η = ((fiber h τ η).card : ℝ) / (extensions τ).card := rfl

lemma marginalMass_nonneg (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U) :
    0 ≤ marginalMass h τ η := by
  rw [mass_eq]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma marginalMass_sum (h : U ⊆ Λ) (τ : Coloring (exterior Λ))
    (hn : (extensions τ).Nonempty) : ∑ η, marginalMass h τ η = 1 := by
  simp only [mass_eq, ← sum_div, ← Nat.cast_sum, fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ, filter_true]
  exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne')

lemma marginalTV_le_one (h : U ⊆ Λ) (τ τ' : Coloring (exterior Λ))
    (hn : (extensions τ).Nonempty) (hn' : (extensions τ').Nonempty) :
    marginalTV h τ τ' ≤ 1 := by
  have t : ∑ η, |marginalMass h τ η - marginalMass h τ' η| ≤
      ∑ η, (marginalMass h τ η + marginalMass h τ' η) := by
    apply sum_le_sum
    intro η _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (marginalMass_nonneg h τ η),
      abs_of_nonneg (marginalMass_nonneg h τ' η)])
  rw [sum_add_distrib, marginalMass_sum h τ hn, marginalMass_sum h τ' hn'] at t
  unfold marginalTV
  linarith

variable {v : Vertex}

abbrev leftInc (v : Vertex) (U : Finset Vertex) : U ⊆ insert v U := subset_insert _ _
abbrev rightInc (v : Vertex) (U : Finset Vertex) : ({v} : Finset Vertex) ⊆ insert v U :=
  singleton_subset_iff.mpr (mem_insert_self _ _)

def splitColors (hv : v ∉ U) :
    Coloring (insert v U : Finset Vertex) ≃ Coloring U × Coloring ({v} : Finset Vertex) where
  toFun a := (proj (leftInc v U) a, proj (rightInc v U) a)
  invFun p x := if hx : x.val ∈ U then p.1 ⟨_, hx⟩ else
    p.2 ⟨_, mem_singleton.mpr ((mem_insert.mp x.property).resolve_right hx)⟩
  left_inv a := by
    funext x
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext x
      simp [proj, restrict₂, x.property]
    · funext x
      have hx := mem_singleton.mp x.property
      have hu : x.val ∉ U := hx.symm ▸ hv
      simp [proj, restrict₂, hu]

lemma joint_mass (hv : v ∉ U) (h : insert v U ⊆ Λ)
    (k : ({v} : Finset Vertex) ⊆ Λ \ U)
    (τ : Coloring (exterior Λ)) (η : Coloring U) (a : Coloring ({v} : Finset Vertex)) :
    marginalMass h τ ((splitColors hv).symm (η,a)) =
    marginalMass ((leftInc v U).trans h) τ η * marginalMass k (pin τ η) a := by
  let i := (leftInc v U).trans h
  have eq : fiber h τ ((splitColors hv).symm (η,a)) =
      (fiber i τ η).filter (fun σ => proj k (proj sdiff_subset σ) = a) := by
    ext σ
    simp only [fiber, mem_filter, Equiv.eq_symm_apply, and_assoc]
    rw [Prod.mk.injEq]
    rfl
  rw [mass_eq, eq, mass_eq, mass_eq]
  by_cases hn : (fiber i τ η).Nonempty
  · have card := fiber_card i τ η hn (fun _ => True)
    simp only [filter_true] at card
    rw [fiber_card i τ η hn (fun r => proj k r = a), card]
    have ne : ((extensions (pin τ η)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr (pin_ne i τ η hn)).ne'
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ ne]
    rfl
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Conditional TV estimate that also handles zero-mass fibers. -/
lemma row_bound {α : Type} [Fintype α] (p q D : ℝ) (f g : α → ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ D)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (sf : p ≠ 0 → ∑ a, f a = 1) (sg : q ≠ 0 → ∑ a, g a = 1)
    (ht : p ≠ 0 → q ≠ 0 → (1/2 : ℝ) * ∑ a, |f a - g a| ≤ D) :
    ∑ a, |p * f a - q * g a| ≤ |p-q| + p * (2*D) := by
  by_cases hq0 : q = 0
  · subst q
    simp only [zero_mul, sub_zero, abs_of_nonneg hp, abs_of_nonneg (mul_nonneg hp (hf _)),
      ← mul_sum]
    by_cases h : p = 0
    · simp [h]
    rw [sf h, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hp (by linarith))
  by_cases hp0 : p = 0
  · subst p
    simp only [zero_mul, zero_sub, abs_neg, abs_of_nonneg hq, abs_of_nonneg (mul_nonneg hq (hg _)),
      ← mul_sum, sg hq0, mul_one, add_zero, le_refl]
  calc
    _ ≤ ∑ a, (|p-q| * g a + p * |f a - g a|) := by
      apply sum_le_sum
      intro a _
      rw [show p * f a - q * g a = (p-q) * g a + p * (f a - g a) by
        rw [sub_mul, mul_sub]; abel]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (hg a)])
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sg hq0, mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [ht hp0 hq0]) hp) _

lemma support_of_ne (h : U ⊆ Λ) (τ : Coloring (exterior Λ)) (η : Coloring U)
    (hp : marginalMass h τ η ≠ 0) : (extensions (pin τ η)).Nonempty := by
  apply pin_ne h
  by_contra he
  exact hp (by rw [mass_eq, not_nonempty_iff_eq_empty.mp he]; simp)

lemma tv_insert (hv : v ∉ U) (h : insert v U ⊆ Λ)
    (k : ({v} : Finset Vertex) ⊆ Λ \ U)
    (τ τ' : Coloring (exterior Λ)) (hn : (extensions τ).Nonempty)
    (D : ℝ) (hd : 0 ≤ D)
    (ht : ∀ η : Coloring U, (extensions (pin τ η)).Nonempty →
      (extensions (pin τ' η)).Nonempty → marginalTV k (pin τ η) (pin τ' η) ≤ D) :
    marginalTV h τ τ' ≤ marginalTV ((leftInc v U).trans h) τ τ' + D := by
  let i := (leftInc v U).trans h
  have row (η : Coloring U) := row_bound (marginalMass i τ η) (marginalMass i τ' η) D
    (marginalMass k (pin τ η)) (marginalMass k (pin τ' η))
    (marginalMass_nonneg ..) (marginalMass_nonneg ..) hd
    (marginalMass_nonneg k _) (marginalMass_nonneg k _)
    (fun hp => marginalMass_sum _ _ (support_of_ne i τ η hp))
    (fun hq => marginalMass_sum _ _ (support_of_ne i τ' η hq))
    (fun hp hq => ht η (support_of_ne i τ η hp) (support_of_ne i τ' η hq))
  have total := sum_le_sum (s := univ) (fun η _ => row η)
  rw [sum_add_distrib, ← sum_mul, marginalMass_sum i τ hn, one_mul] at total
  unfold marginalTV
  rw [← (splitColors hv).symm.sum_comp, Fintype.sum_prod_type]
  simp only [joint_mass hv h k]
  linarith
/-- The two boundaries can differ only at the specified vertex. -/
def AgreeOff (τ τ' : Coloring (exterior Λ)) (y : Vertex) :=
  ∀ z : exterior Λ, z.val ≠ y → τ z = τ' z

lemma pin_agree {τ τ' : Coloring (exterior Λ)} {y : Vertex}
    (ha : AgreeOff τ τ' y) (η : Coloring U) :
    AgreeOff (pin τ η) (pin τ' η) y := by
  intro z hz
  unfold pin
  split
  · rfl
  · exact ha _ hz

/-- Local form. Only deletions from the given region need to be controlled. -/
theorem tv_le_sum (h : U ⊆ Λ) (τ τ' : Coloring (exterior Λ))
    (hn : (extensions τ).Nonempty) (hn' : (extensions τ').Nonempty)
    (y : Vertex) (ha : AgreeOff τ τ' y) (B : Vertex → ℝ) (hb : ∀ x, 0 ≤ B x)
    (site : ∀ (W : Finset Vertex), W ⊆ Λ → ∀ (x : Vertex), x ∈ U →
      ∀ (k : ({x} : Finset Vertex) ⊆ W) (s t : Coloring (exterior W)),
      (extensions s).Nonempty → (extensions t).Nonempty → AgreeOff s t y →
      marginalTV k s t ≤ B x) :
    marginalTV h τ τ' ≤ ∑ x ∈ U, B x := by
  induction U using Finset.induction_on with
  | empty =>
    have unique (s : Coloring (exterior Λ)) (hs : (extensions s).Nonempty)
        (η : Coloring (∅ : Finset Vertex)) : marginalMass h s η = 1 := by
      rw [mass_eq]
      have e : fiber h s η = extensions s := by
        apply filter_true_of_mem
        intro σ _
        funext x
        exact False.elim (notMem_empty _ x.property)
      rw [e]
      exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
    simp [marginalTV, unique τ hn, unique τ' hn']
  | @insert x S hx ih =>
    have k : ({x} : Finset Vertex) ⊆ Λ \ S :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h (mem_insert_self ..), hx⟩)
    have step := tv_insert hx h k τ τ' hn (B x) (hb x)
      (fun η h₁ h₂ => site _ sdiff_subset x (mem_insert_self ..) k _ _ h₁ h₂ (pin_agree ha η))
    have prev := ih ((leftInc x S).trans h)
      (fun W hw z hz => site W hw z (mem_insert_of_mem hz))
    rw [sum_insert hx, add_comm]
    exact step.trans (add_le_add_left prev _)

def SingleSite (C c : ℝ) : Prop :=
  ∀ (Λ : Finset Vertex) (x : Vertex) (k : ({x} : Finset Vertex) ⊆ Λ)
    (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
    (extensions τ).Nonempty → (extensions τ').Nonempty →
    τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
    marginalTV k τ τ' ≤ C * Real.exp (-c * (latticeDistance y.val x : ℝ))

def Joint (C c : ℝ) : Prop :=
  ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
    (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
    (extensions τ).Nonempty → (extensions τ').Nonempty →
    τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
    marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
      Real.exp (-c * (distanceTo y.val hne : ℝ))

/-- A sitewise sum retains the actual distances of all observed vertices. -/
theorem tv_le_sum_exp {C c : ℝ} (hC : 0 < C) (ss : SingleSite C c)
    (h : U ⊆ Λ) (τ τ' : Coloring (exterior Λ))
    (hn : (extensions τ).Nonempty) (hn' : (extensions τ').Nonempty)
    (y : Vertex) (ha : AgreeOff τ τ' y) :
    marginalTV h τ τ' ≤ ∑ x ∈ U, C * Real.exp (-c * (latticeDistance y x : ℝ)) := by
  apply tv_le_sum h τ τ' hn hn' y ha _ (fun _ => mul_nonneg hC.le (Real.exp_pos _).le)
  intro W _ x _ k s t hs ht he
  by_cases eq : s = t
  · subst t
    simpa [marginalTV] using (mul_nonneg hC.le
      (Real.exp_pos (-c * (latticeDistance y x : ℝ))).le)
  obtain ⟨z, hz⟩ := Function.ne_iff.mp eq
  have zy : z.val = y := Classical.byContradiction fun ne => hz (he z ne)
  subst y
  exact ss W x k s t z hs ht hz (fun w hw => he w (fun e => hw (Subtype.ext e)))

@[simp] lemma distance_singleton (y x : Vertex) :
    distanceTo y (singleton_nonempty x) = latticeDistance y x := by
  simp [distanceTo]

/-- The constants are preserved in both directions. -/
theorem joint_iff_singleSite {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Joint C c ↔ SingleSite C c := by
  constructor
  · intro H L x k s t y hs ht hd ha
    simpa using H L {x} k (singleton_nonempty x) s t y hs ht hd ha
  intro ss L V h hv s t y hs ht _ ha
  have agree : AgreeOff s t y.val := fun z hz => ha z (fun e => hz (congrArg Subtype.val e))
  refine (tv_le_sum_exp hC ss h s t hs ht _ agree).trans ?_
  calc
    _ ≤ ∑ _x ∈ V, C * Real.exp (-c * (distanceTo y.val hv : ℝ)) := by
      apply sum_le_sum
      intro x hx
      have hm : distanceTo y.val hv ≤ latticeDistance y.val x :=
        min'_le _ _ (mem_image_of_mem _ hx)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hm) (neg_nonpos.mpr hc.le))) hC.le
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (V.card : ℝ)]

theorem strongSpatialMixing_iff_singleSite :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Λ U : Finset Vertex) (hU : U ⊆ Λ) (hne : U.Nonempty)
        (τ τ' : Coloring (exterior Λ)) (y : exterior Λ),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (∀ z : exterior Λ, z ≠ y → τ z = τ' z) →
        marginalTV hU τ τ' ≤ C * (U.card : ℝ) *
          Real.exp (-c * (distanceTo y.val hne : ℝ))) ↔
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SingleSite C c) := by
  constructor
  · rintro ⟨C,c,hC,hc,H⟩
    exact ⟨C,c,hC,hc,(joint_iff_singleSite hC hc).mp H⟩
  · rintro ⟨C,c,hC,hc,H⟩
    exact ⟨C,c,hC,hc,(joint_iff_singleSite hC hc).mpr H⟩

namespace SpecialCases
theorem singletonStrongSpatialMixing :
    exists C c : ℝ, 0 < C ∧ 0 < c ∧
      forall (v : Vertex) (τ τ' : Coloring (exterior ({v} : Finset Vertex))) (y : exterior ({v} : Finset Vertex)),
        (extensions τ).Nonempty → (extensions τ').Nonempty →
        τ y ≠ τ' y → (forall z : exterior ({v} : Finset Vertex), z ≠ y → τ z = τ' z) →
        marginalTV (fun _ hx => hx : ({v} : Finset Vertex) ⊆ ({v} : Finset Vertex)) τ τ' ≤
          C * (1 : ℝ) * Real.exp (-c * (distanceTo y.val (Finset.singleton_nonempty v) : ℝ)) := by
  refine ⟨Real.exp 1, 1, Real.exp_pos _, one_pos, ?_⟩
  intro v s t y hs ht _ _
  obtain ⟨_, w, hw, he⟩ := y.property
  have hw' := mem_singleton.mp hw
  subst w
  have e : latticeDistance y.val v = 1 := by
    unfold latticeDistance at he ⊢
    omega
  rw [distance_singleton, e, Nat.cast_one, mul_one, mul_one, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
  exact marginalTV_le_one _ s t hs ht

end SpecialCases
end PC000657

#print axioms PC000657.strongSpatialMixing_iff_singleSite
#print axioms PC000657.SpecialCases.singletonStrongSpatialMixing
