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
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Perm
@[expose] public section
-- PC-657. Partial formalization. The local comparison remains a hypothesis.
-- GigaChat 4 708B (cloud.ru) and OpenAI Codex GPT-6. See README for roles.
-- Solution.lean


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

-- Repair.lean


namespace PC000657.Strip
open Finset
variable {L U : Finset Vertex}

def neighbors (x : Vertex) : Finset Vertex :=
  {(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)}

lemma nearby {x y : Vertex} (h : latticeDistance x y = 1) : y ∈ neighbors x := by
  simp only [neighbors, mem_insert, mem_singleton, Prod.ext_iff]
  unfold latticeDistance at h
  omega

lemma rev {x y : Vertex} (h : latticeDistance x y = 1) : latticeDistance y x = 1 := by
  unfold latticeDistance at *
  omega

lemma spare (x : Vertex) (f : Vertex → Fin 5) :
    ∃ a : Fin 5, ∀ y, latticeDistance x y = 1 → a ≠ f y := by
  have hn : (neighbors x).card ≤ 4 := by
    unfold neighbors
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  have hh : ¬ (univ : Finset (Fin 5)) ⊆ (neighbors x).image f := by
    intro he
    have := (card_le_card he).trans (card_image_le.trans hn)
    simp at this
  obtain ⟨a, _, ha⟩ := not_subset.mp hh
  exact ⟨a, fun y hy e => ha (mem_image.mpr ⟨y, nearby hy, e.symm⟩)⟩

/-- A partial proper assignment can be filled greedily with five colors. -/
lemma fill (s : Coloring (exterior L)) (σ : Coloring L) (S : Finset Vertex)
    (sub : S ⊆ L)
    (ok : ∀ x y : scope L, x.val ∉ S → y.val ∉ S → latticeDistance x.val y.val = 1 →
      extendColoring s σ x ≠ extendColoring s σ y) :
    ∃ r ∈ extensions s, ∀ x : L, x.val ∉ S → r x = σ x := by
  induction S using Finset.induction_on generalizing σ with
  | empty =>
    exact ⟨σ, (mem_extensions_iff ..).mpr (fun x y => ok x y (notMem_empty _) (notMem_empty _)),
      fun _ _ => rfl⟩
  | @insert v S hv ih =>
    classical
    let f (x : Vertex) := if h : x ∈ (L : Set Vertex) ∪ exterior L then
      extendColoring s σ ⟨x,h⟩ else 0
    obtain ⟨a, ha⟩ := spare v f
    let t : Coloring L := fun x => if x.val = v then a else σ x
    have val (x : scope L) : extendColoring s t x = if x.val = v then a else f x.val := by
      simp only [t, f, dite_eq_left x.property, extendColoring]
      by_cases hx : x.val ∈ L
      · simp [hx]
      · have ne : x.val ≠ v := fun e => hx (e.symm ▸ sub (mem_insert_self _ _))
        simp [hx, ne]
    have good : ∀ x y : scope L, x.val ∉ S → y.val ∉ S → latticeDistance x.val y.val = 1 →
        extendColoring s t x ≠ extendColoring s t y := by
      intro x y hx hy he
      rw [val, val]
      split <;> split
      · rename_i ex ey; simp [ex, ey, latticeDistance] at he
      · rename_i ex _
        exact ha _ (ex ▸ he)
      · rename_i _ ey
        exact (ha _ (ey ▸ rev he)).symm
      · rename_i ex ey
        simpa only [f, dite_eq_left x.property, dite_eq_left y.property] using
          ok x y (by simp [hx, ex]) (by simp [hy, ey]) he
    obtain ⟨r, hr, e⟩ := ih t ((subset_insert ..).trans sub) good
    refine ⟨r, hr, fun x hx => ?_⟩
    simp only [mem_insert, not_or] at hx
    rw [e x hx.2]
    exact ite_eq_right hx.1

def Shield (s t : Coloring (exterior L)) (S : Finset Vertex) : Prop :=
  ∀ (x : L) (y : exterior L), latticeDistance x.val y.val = 1 → x.val ∉ S → s y = t y

lemma repair (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (S : Finset Vertex) (sub : S ⊆ L) (shield : Shield s t S)
    (σ : Coloring L) (hs : σ ∈ extensions s) :
    ∃ r ∈ extensions t, ∀ x : L, x.val ∉ S → r x = σ x := by
  obtain ⟨r,hr⟩ := ht
  rw [mem_extensions_iff] at hs hr
  apply fill t σ S sub
  intro x y hx hy he
  have far (u : scope L) (hu : u.val ∉ L) :
      extendColoring t σ u = extendColoring t r u := by simp [extendColoring, hu]
  have near (u v : scope L) (hu : u.val ∈ L) (h : u.val ∉ S)
      (e : latticeDistance u.val v.val = 1) : extendColoring t σ u ≠ extendColoring t σ v := by
    have eq : extendColoring t σ v = extendColoring s σ v := by
      unfold extendColoring
      split
      · rfl
      · exact (shield ⟨_,hu⟩ _ e h).symm
    rw [eq]
    simpa only [extendColoring, dite_eq_left hu] using hs u v e
  by_cases a : x.val ∈ L
  · exact near x y a hx he
  by_cases b : y.val ∈ L
  · exact (near y x b hy (rev he)).symm
  rw [far _ a, far _ b]
  exact hr _ _ he

lemma fiber_bound (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (S : Finset Vertex) (sub : S ⊆ L) (shield : Shield s t S)
    (η : Coloring (L \ S : Finset Vertex)) :
    (fiber sdiff_subset s η).card ≤ 5^S.card * (fiber sdiff_subset t η).card := by
  have upper : (fiber sdiff_subset s η).card ≤ 5^S.card := by
    have inj : Set.InjOn (proj sub) ↑(fiber sdiff_subset s η) := by
      intro a ha b hb eq
      have e : proj (sdiff_subset : L \ S ⊆ L) a = proj sdiff_subset b :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      funext x
      by_cases hx : x.val ∈ S
      · exact congrFun eq ⟨_, hx⟩
      exact congrFun e ⟨_, mem_sdiff.mpr ⟨x.property,hx⟩⟩
    rw [← card_image_of_injOn inj]
    simpa [Coloring, Fintype.card_fun] using card_le_univ ((fiber sdiff_subset s η).image (proj sub))
  by_cases hn : (fiber sdiff_subset s η).Nonempty
  · obtain ⟨σ,hσ⟩ := hn
    obtain ⟨hs,he⟩ := mem_filter.mp hσ
    obtain ⟨r,hr,e⟩ := repair s t ht S sub shield σ hs
    have pos : (fiber sdiff_subset t η).Nonempty := by
      refine ⟨r, mem_filter.mpr ⟨hr, ?_⟩⟩
      refine Eq.trans ?_ he
      funext x
      exact e ⟨_, (mem_sdiff.mp x.property).1⟩ (mem_sdiff.mp x.property).2
    exact upper.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr pos))
  simp [not_nonempty_iff_eq_empty.mp hn]

end PC000657.Strip

-- EdgeDual.lean


namespace PC000657.Edge
open Finset
noncomputable section

variable {Ω J : Type} [Fintype Ω] [Fintype J]

structure Mix (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

namespace Mix
variable (μ : Mix Ω)
def E (f : Ω → ℝ) := ∑ i, μ.w i * f i

theorem mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : μ.E f ≤ μ.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem const (x : ℝ) : μ.E (fun _ => x) = x := by
  simp only [E, ← sum_mul, μ.norm, one_mul]

theorem add (f g : Ω → ℝ) : μ.E (fun i => f i + g i) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) : μ.E (fun i => f i - g i) = μ.E f - μ.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (x : ℝ) (f : Ω → ℝ) : μ.E (fun i => x * f i) = x * μ.E f := by
  simp only [E, mul_sum, mul_left_comm x]

theorem swap (f : J → Ω → ℝ) : μ.E (fun i => ∑ j, f j i) = ∑ j, μ.E (f j) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem square (f : Ω → ℝ) : μ.E f ^ 2 ≤ μ.E (fun i => f i ^ 2) := by
  have h := μ.mono (f := fun i => (2*μ.E f)*f i - μ.E f ^ 2)
    (g := fun i => f i ^ 2) fun i => by nlinarith [sq_nonneg (μ.E f - f i)]
  rw [sub, scale, const] at h
  linarith

/-- The normalized common count and both denominators use one mixing law. -/
theorem envelope (q x y : Ω → ℝ) (u : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hM : 0 < max (μ.E x) (μ.E y)) :
    1 - μ.E q / max (μ.E x) (μ.E y) ≤
      μ.E (fun i => 1 - 2*u*Real.sqrt (q i) + u^2*max (x i) (y i)) := by
  let M := max (μ.E x) (μ.E y)
  let s := μ.E (fun i => Real.sqrt (q i))
  have h : s^2 ≤ μ.E q := by
    simpa only [Real.sq_sqrt (hq _)] using μ.square (fun i => Real.sqrt (q i))
  have h' : 2*u*s - u^2*M ≤ μ.E q / M := by
    rw [le_div_iff₀ hM]
    linarith only [h, sq_nonneg (s-u*M)]
  have mm : M ≤ μ.E (fun i => max (x i) (y i)) :=
    max_le (μ.mono fun i => le_max_left _ _) (μ.mono fun i => le_max_right _ _)
  rw [add, sub, const, scale, scale]
  unfold s M at *
  linarith only [h', mul_le_mul_of_nonneg_left mm (sq_nonneg u)]

def pen (m v x y : ℝ) := (4*m)⁻¹ * (m*x+y-v)^2

theorem product (x y : Ω → ℝ) (m v : ℝ) (hm : 0 < m) :
    μ.E x * μ.E y ≤ v * μ.E x + μ.E (fun i => pen m v (x i) (y i)) := by
  have h := μ.square (fun i => m*x i + y i - v)
  rw [sub, add, scale, const] at h
  unfold pen
  rw [scale, ← sub_le_iff_le_add', le_inv_mul_iff₀ (by positivity : (0:ℝ)<4*m)]
  linarith only [h, sq_nonneg (m*μ.E x-μ.E y+v)]

def dual (m v t l n R : ℝ) (g b z h : ℝ) (P D : J → ℝ) :=
  g + v*b + l*h + pen m v b (z+t*h) + R * ∑ j, pen n 0 (P j) (D j)

/-- A certificate on pure rows bounds products of averages for any distribution.
Only the mixture must satisfy the linear equality. -/
theorem mixture (m v t l n R : ℝ) (hm : 0 < m) (hn : 0 < n) (hR : 0 ≤ R)
    (g b z h : Ω → ℝ) (P D : J → Ω → ℝ) (zero : μ.E h = 0)
    (rows : ∀ i, dual m v t l n R (g i) (b i) (z i) (h i)
      (fun j => P j i) (fun j => D j i) ≤ -1/125) :
    μ.E g + μ.E b * μ.E z + R * ∑ j, μ.E (P j) * μ.E (D j) ≤ -1/125 := by
  have main := μ.product b (fun i => z i + t*h i) m v hm
  rw [add, scale, zero, mul_zero, add_zero] at main
  have rest := sum_le_sum (s := univ) fun j _ => μ.product (P j) (D j) n 0 hn
  simp only [zero_mul, zero_add] at rest
  have upper := μ.mono rows
  unfold dual at upper
  rw [add, add, add, add, scale, scale, zero, mul_zero, add_zero,
    scale, swap (f := fun j i => pen n 0 (P j i) (D j i)), const] at upper
  linarith only [main, mul_le_mul_of_nonneg_left rest hR, upper]

theorem centered (p C : J → ℝ) (s d : ℝ) (mean : ∑ j, (C j - d) = 0) :
    ∑ j, p j * C j = (∑ j, p j)*d + ∑ j, (p j-s)*(C j-d) := by
  have eq (j : J) : p j * C j = p j*d + (p j-s)*(C j-d) + s*(C j-d) := by ring
  simp only [eq, sum_add_distrib, ← sum_mul, ← mul_sum, mean, mul_zero, add_zero]

/-- The finite test implies the two-step contraction, given the row coordinates
and the common mixing law. The color index J excludes both changed colors. -/
theorem contraction (m v t l n r R : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (a b c s d : Ω → ℝ) (p C : J → Ω → ℝ)
    (ha : 0 ≤ μ.E a) (ha' : μ.E a < 1)
    (ratio : μ.E a = r + (1-r)*μ.E b)
    (mass : ∑ j, μ.E (p j) = 1 - μ.E a - μ.E b)
    (mean : ∑ j, (μ.E (C j) - μ.E d) = 0)
    (pos : 0 ≤ ∑ j, μ.E (p j) * μ.E (C j))
    (rows : ∀ i, dual m v t l n R ((1-r)*(R*d i-1)) (b i)
      (1-r+c i-R*(2-r)*d i) (a i-r-(1-r)*b i)
      (fun j => p j i-s i) (fun j => C j i-d i) ≤ -1/125) :
    (μ.E b * μ.E c + r * ∑ j, μ.E (p j) * μ.E (C j)) / (1-μ.E a) ≤ 124/125 := by
  have zero : μ.E (fun i => a i-r-(1-r)*b i) = 0 := by
    rw [sub, sub, const, scale, ratio]
    ring
  have up := μ.mixture m v t l n R hm hn (hr.trans hrR)
    (fun i => (1-r)*(R*d i-1)) b (fun i => 1-r+c i-R*(2-r)*d i)
    _ (fun j i => p j i-s i) (fun j i => C j i-d i) zero rows
  simp only [sub, add, scale, const] at up
  have center := centered (fun j => μ.E (p j)) (fun j => μ.E (C j)) (μ.E s) (μ.E d) mean
  rw [mass] at center
  have bound : μ.E a - 1 + μ.E b * μ.E c + R * ∑ j, μ.E (p j) * μ.E (C j) ≤ -1/125 := by
    rw [center, ratio]
    linarith only [up]
  rw [div_le_iff₀ (sub_pos.mpr ha')]
  linarith only [ha, bound, mul_le_mul_of_nonneg_right hrR pos]

end Mix
end
end PC000657.Edge
#print axioms PC000657.Edge.Mix.envelope
#print axioms PC000657.Edge.Mix.contraction

-- EdgeLists.lean

namespace PC000657.Edge
open Finset
noncomputable section

/-- Every retained symbol has the same multiplicity among minimal sublists. -/
theorem multiplicity {α : Type} [DecidableEq α] (L : Finset α) (x : α)
    (hx : x ∈ L) (k : ℕ) :
    ((L.powersetCard (k+1)).filter fun A => x ∈ A).card = (L.card-1).choose k := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  apply card_bij (fun A _ => A.erase x)
  · intro A h
    obtain ⟨hA, hxA⟩ := mem_filter.mp h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub, by
      rw [card_erase_of_mem hxA,card,Nat.add_sub_cancel]⟩
  · intro A hA B hB eq
    rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2,eq]
  · intro B hB
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hB
    have no : x ∉ B := fun hxB => notMem_erase _ _ (sub hxB)
    refine ⟨insert x B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      mem_insert_self _ _⟩,erase_insert no⟩
    · exact insert_subset hx (sub.trans (erase_subset _ _))
    · rw [card_insert_of_notMem no,card]

/-- Use any test function, for example the indicator of avoiding two
specified child colors. The coefficient is independent of that test. -/
theorem expandList {α : Type} [DecidableEq α] (L : Finset α) (k : ℕ)
    (hk : k < L.card) (f : α → ℝ) :
    ∑ x ∈ L, f x =
      (∑ A ∈ L.powersetCard (k+1), ∑ x ∈ A, f x) / ((L.card-1).choose k : ℝ) := by
  have pos : 0 < ((L.card-1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ L.card-1 by omega)
  rw [eq_div_iff pos.ne']
  have eq (A : Finset α) (h : A ∈ L.powersetCard (k+1)) :
      ∑ x ∈ A, f x = ∑ x ∈ L, if x ∈ A then f x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp h).1]
  rw [sum_congr rfl eq, sum_comm, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiplicity L x hx, mul_comm]

variable {Ω : Type} [Fintype Ω]
def normalize (w Z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < Z i)
    (ht : 0 < ∑ i, w i * Z i) : Mix Ω where
  w i := w i*Z i / ∑ j, w j*Z j
  pos i := div_nonneg (mul_nonneg (hw i) (hz i).le) ht.le
  norm := by rw [← sum_div, div_self ht.ne']

/-- A single mixture simultaneously represents every coordinate of the
normalized count tensor. The weights never depend on X. -/
theorem coordinate (w Z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < Z i)
    (ht : 0 < ∑ i, w i * Z i) (X : Ω → ℝ) :
    (normalize w Z hw hz ht).E (fun i => X i/Z i) =
      (∑ i, w i*X i)/(∑ i, w i*Z i) := by
  unfold Mix.E
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  simp only [normalize,div_mul_div_comm]
  rw [mul_right_comm, mul_div_mul_right _ _ (hz i).ne']

end
end PC000657.Edge
#print axioms PC000657.Edge.expandList
#print axioms PC000657.Edge.coordinate

-- EdgeInterval.lean


namespace PC000657.Edge.Mix
open Finset
noncomputable section
variable {J : Type} [Fintype J]

def score (m v t l n R a b c d : ℝ) (P D : J → ℝ) (r : ℝ) :=
  dual m v t l n R ((1-r)*(R*d-1)) b (1-r+c-R*(2-r)*d)
    (a-r-(1-r)*b) P D

private theorem quadratic {x y L R r A B T : ℝ}
    (lo : L ≤ r) (hi : r ≤ R) (ht : 0 ≤ T)
    (left : A+B*L+T*(x+y*L)^2 ≤ -1/125)
    (right : A+B*R+T*(x+y*R)^2 ≤ -1/125) :
    A+B*r+T*(x+y*r)^2 ≤ -1/125 := by
  rcases (lo.trans hi).eq_or_lt with eq|lt
  · rwa [le_antisymm lo (hi.trans eq.ge)] at left
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg y))
      (sub_nonneg.mpr hi)) (sub_nonneg.mpr lo)) (sub_nonneg.mpr lt.le)]

/-- R is kept fixed in the majorant, even when evaluating the left endpoint. -/
theorem endpoints (m v t l n R a b c d : ℝ) (P D : J → ℝ) (L r : ℝ)
    (hm : 0 < m) (lo : L ≤ r) (hi : r ≤ R)
    (left : score m v t l n R a b c d P D L ≤ -1/125)
    (right : score m v t l n R a b c d P D R ≤ -1/125) :
    score m v t l n R a b c d P D r ≤ -1/125 := by
  let A := R*d-1+v*b+l*(a-b)+R*∑ j, pen n 0 (P j) (D j)
  let B := 1-R*d+l*(b-1)
  let x := m*b+1+c-2*R*d+t*(a-b)-v
  let y := -1+R*d+t*(b-1)
  have eq (s : ℝ) : score m v t l n R a b c d P D s =
      A+B*s+(4*m)⁻¹*(x+y*s)^2 := by
    unfold score dual A B x y
    rw [show pen m v b (1-s+c-R*(2-s)*d+t*(a-s-(1-s)*b)) =
      (4*m)⁻¹*(x+y*s)^2 by unfold pen x y; ring]
    unfold x y
    ring
  rw [eq] at left right ⊢
  exact quadratic lo hi (by positivity) left right

/-- A lower integer square root yields an upper bound on the normalized step. -/
theorem roundStep (Z M q U s : ℝ) (hz : 0 < Z) (hu : 0 ≤ U)
    (root : s^2 ≤ 1000^2*q*Z) :
    1 - 2*(U/100)*Real.sqrt (q/Z) + (U/100)^2*(M/Z) ≤
      (50000*Z-U*s+5*U^2*M)/(50000*Z) := by
  have hq : 0 ≤ q := by
    apply nonneg_of_mul_nonneg_left _ hz
    linarith only [root, sq_nonneg s]
  have small : s ≤ 1000 * Real.sqrt (q/Z) * Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    convert root using 1
    field_simp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left small hu]

end
end PC000657.Edge.Mix
#print axioms PC000657.Edge.Mix.endpoints
#print axioms PC000657.Edge.Mix.roundStep

-- EdgeScale.lean

namespace PC000657.Edge.Mix
open Finset

/- All data are cast to reals. The two quotient bounds are supplied by
integer ceiling divisions in the external checker. -/
set_option maxHeartbeats 1800000 in
theorem scaled {J : Type} [Fintype J] (w Q Z A B P S c M V T L N R r : ℝ)
    (X Y : J → ℝ) (hw : 0 < w) (hq : 0 < Q) (hz : 0 < Z)
    (hm : 0 < M) (hn : 0 < N)
    (H W G u v : ℝ)
    (eqH : H = Q*A-r*Z-(Q-r)*B)
    (eqW : W = (Q-r)*w*Q^2*Z+c*w*Q^2-R*(2*Q-r)*S+T*H*Q*w+(M*B-V*Z)*w*Q^2)
    (eqG : G = (Q-r)*(R*S-w*Q^2*Z)+V*B*w*Q^2+L*H*w*Q)
    (up : W^2 ≤ u*(4*M*w*Q^2*Z))
    (vp : R*Q*(∑ j, (N*(w*X j-P)+w*Y j-S)^2) ≤ v*(4*N*w*Z))
    (test : G+u+v ≤ -(w*Q^3*Z)/125) :
    score (M/Q) (V/Q) (T/Q) (L/Q) (N/Q) (R/Q) (A/Z) (B/Z) (c/(Q*Z))
      (S/(w*Q*Z)) (fun j => X j/Z-P/(w*Z)) (fun j => Y j/(Q*Z)-S/(w*Q*Z))
      (r/Q) ≤ -1/125 := by
  let D := w*Q^3*Z
  let h := A/Z-r/Q-(1-r/Q)*(B/Z)
  let z := 1-r/Q+c/(Q*Z)-R/Q*(2-r/Q)*(S/(w*Q*Z))
  have hh : h = H/(Q*Z) := by
    unfold h
    rw [eqH]
    field_simp
  have gg : D*((1-r/Q)*(R/Q*(S/(w*Q*Z))-1)+V/Q*(B/Z)+L/Q*h) = G := by
    rw [hh, eqG]
    unfold D
    field_simp
  have ww : M/Q*(B/Z)+(z+T/Q*h)-V/Q = W/D := by
    rw [hh, eqW]
    unfold z D
    field_simp
    ring
  have first : D * pen (M/Q) (V/Q) (B/Z) (z+T/Q*h) ≤ u := by
    unfold pen
    rw [ww]
    convert (div_le_iff₀ (by positivity : 0 < 4*M*w*Q^2*Z)).mpr up using 1
    unfold D
    field_simp
  have single (j : J) : D * (R/Q * pen (N/Q) 0 (X j/Z-P/(w*Z))
      (Y j/(Q*Z)-S/(w*Q*Z))) =
      R*Q*(N*(w*X j-P)+w*Y j-S)^2 / (4*N*w*Z) := by
    unfold D pen
    field_simp
    ring
  have rest := sum_le_sum (s := univ) fun j _ => (single j).le
  simp only [← mul_sum, ← sum_div] at rest
  have last := rest.trans ((div_le_iff₀ (by positivity : 0 < 4*N*w*Z)).mpr vp)
  apply le_of_mul_le_mul_left _ (show 0 < D by unfold D; positivity)
  unfold score dual
  rw [mul_add, mul_add, gg]
  exact (add_le_add (add_le_add le_rfl first) last).trans (by
    unfold D
    linarith only [test])

end PC000657.Edge.Mix
#print axioms PC000657.Edge.Mix.scaled

-- EdgeCoupling.lean


namespace PC000657.Edge
open Finset
noncomputable section
variable {J Y : Type} [Fintype J] [Fintype Y]

def dist (p q : Y → ℝ) := (1/2 : ℝ) * ∑ y, |p y - q y|

theorem triangle (p q r : Y → ℝ) : dist p r ≤ dist p q + dist q r := by
  unfold dist
  rw [← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => abs_sub_le _ _ _) (by norm_num)

omit [Fintype Y] in
/-- Transport the excess to the color forbidden on the first side.
The functions indexed by colors may be joint distributions on any observation. -/
theorem split (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : b < 1) (mass : ∑ j, p j = 1-a-b)
    (y : Y) :
    (b*g y+∑ j, p j*k j y)/(1-a) - (a*f y+∑ j, p j*k j y)/(1-b) =
    (b*(g y-f y)+(a-b)/(1-b)*∑ j, p j*(k j y-f y))/(1-a) := by
  simp only [mul_sub (p _) (k _ y) (f y), sum_sub_distrib, ← sum_mul, mass]
  have h : 0 < 1-a := sub_pos.mpr ha
  have h' : 0 < 1-b := sub_pos.mpr hb
  field_simp
  ring

theorem comparison (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : 0 ≤ b) (hab : b ≤ a)
    (hp : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1-a-b) :
    dist (fun y => (b*g y+∑ j, p j*k j y)/(1-a))
      (fun y => (a*f y+∑ j, p j*k j y)/(1-b)) ≤
    (b*dist g f + (a-b)/(1-b)*∑ j, p j*dist (k j) f)/(1-a) := by
  have a' := sub_pos.mpr ha
  have b' := sub_pos.mpr (hab.trans_lt ha)
  have rat := div_nonneg (sub_nonneg.mpr hab) b'.le
  have point (y : Y) :
      |(b*g y+∑ j, p j*k j y)/(1-a) - (a*f y+∑ j, p j*k j y)/(1-b)| ≤
      (b*|g y-f y|+(a-b)/(1-b)*∑ j, p j*|k j y-f y|)/(1-a) := by
    rw [split a b p f g k ha (hab.trans_lt ha) mass, abs_div, abs_of_pos a']
    apply div_le_div_of_nonneg_right _ a'.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg rat]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ rat)
    simpa only [abs_mul, abs_of_nonneg (hp _)] using
      (abs_sum_le_sum_abs (fun j => p j*(k j y-f y)) univ)
  unfold dist
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => point y) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  simp only [← mul_sum, mul_left_comm _ (1/2 : ℝ)]
  apply le_of_eq
  ring

/-- Common colors have identical unnormalized counts. The maximal coupling
cost of a switch is the missing mass under the larger denominator. -/
theorem switchCost (a b s : ℝ) (ha : a < 1) (hab : b ≤ a) (mass : s = 1-a-b) :
    (b + (a-b)/(1-b)*s)/(1-a) = 1-s/max (1-a) (1-b) := by
  rw [max_eq_right (by linarith), mass]
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr (hab.trans_lt ha)
  field_simp
  ring

end
end PC000657.Edge
#print axioms PC000657.Edge.comparison
#print axioms PC000657.Edge.switchCost

-- EdgePath.lean


namespace PC000657.Edge
open Finset
variable {Y J : Type} [Fintype Y] [Fintype J]

/-- A chain of comparisons can be used even when intermediate laws arise
from incompatible exterior vertices. Only the endpoint laws are retained. -/
theorem path (n : ℕ) (P : ℕ → Y → ℝ) (b : ℕ → ℝ)
    (step : ∀ i < n, dist (P i) (P (i+1)) ≤ b i) :
    dist (P 0) (P n) ≤ ∑ i ∈ range n, b i := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [sum_range_succ]
    exact (triangle _ (P n) _).trans (add_le_add
      (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) (step n (by omega)))

/-- With at most D remaining variation per differing color pair, a child
comparison costs at most D times the missing common mass. -/
theorem child (a b : ℝ) (p : J → ℝ) (f g : Y → ℝ) (k : J → Y → ℝ)
    (ha : a < 1) (hb : 0 ≤ b) (hab : b ≤ a)
    (hp : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1-a-b)
    (D : ℝ) (first : dist g f ≤ D) (rest : ∀ j, dist (k j) f ≤ D) :
    dist (fun y => (b*g y+∑ j, p j*k j y)/(1-a))
      (fun y => (a*f y+∑ j, p j*k j y)/(1-b)) ≤
      (1-(∑ j, p j)/max (1-a) (1-b))*D := by
  refine (comparison _ _ _ f g k ha hb hab hp mass).trans ?_
  rw [← switchCost a b _ ha hab mass, div_mul_eq_mul_div _ _ D, add_mul, mul_assoc, sum_mul]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr ha).le
  exact add_le_add (mul_le_mul_of_nonneg_left first hb)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (rest j) (hp j))
      (div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr (hab.trans_lt ha)).le))

theorem averagePaths {O : Type} [Fintype O] (ν : Mix O)
    (n : ℕ) (f g : Y → ℝ) (P : O → ℕ → Y → ℝ) (w : O → ℕ → ℝ) (K : ℝ)
    (start : ∀ o, P o 0 = f) (stop : ∀ o, P o n = g)
    (step : ∀ o i, i < n → dist (P o i) (P o (i+1)) ≤ w o i*K) :
    dist f g ≤ (∑ o, ∑ i ∈ range n, ν.w o * w o i)*K := by
  have bound (o : O) : dist f g ≤ ∑ i ∈ range n, w o i*K := by
    simpa only [start, stop] using path n (P o) (fun i => w o i*K) (step o)
  have h := ν.mono bound
  rw [Mix.const] at h
  simpa only [Mix.E, sum_mul, mul_sum, mul_assoc] using h
end PC000657.Edge
#print axioms PC000657.Edge.child
#print axioms PC000657.Edge.averagePaths

-- EdgeCombine.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {J Y Ω T : Type} [Fintype J] [Fintype Y] [Fintype Ω] [Fintype T]

/-- One bound per step of every order. Each step uses the same probability
measure on pure rows. The weights absorb outgoing degrees and order averaging. -/
theorem charge (μ : Mix Ω) (f g : Y → ℝ) (K u : ℝ) (hK : 0 ≤ K)
    (q x y : T → Ω → ℝ) (w : T → ℝ) (C : Ω → ℝ)
    (hq : ∀ t i, 0 ≤ q t i) (hw : ∀ t, 0 ≤ w t)
    (den : ∀ t, 0 < max (μ.E (x t)) (μ.E (y t)))
    (paths : dist g f ≤ (∑ t, w t*(1-μ.E (q t)/max (μ.E (x t)) (μ.E (y t))))*K)
    (rounded : ∀ i, (∑ t, w t*(1-2*u*Real.sqrt (q t i)+u^2*max (x t i) (y t i))) ≤ C i) :
    dist g f ≤ μ.E C*K := by
  refine paths.trans (mul_le_mul_of_nonneg_right ?_ hK)
  refine le_trans ?_ (μ.mono rounded)
  rw [Mix.swap (f := fun t i => w t*(1-2*u*Real.sqrt (q t i)+u^2*max (x t i) (y t i)))]
  apply sum_le_sum
  intro t _
  rw [Mix.scale]
  exact mul_le_mul_of_nonneg_left (μ.envelope _ _ _ u (hq t) (den t)) (hw t)

/-- From the two endpoint tests per pure row and the outgoing TV charges
to a joint comparison for an arbitrary observation space Y. -/
theorem combine (μ : Mix Ω) (m v t l n L r R K : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 ≤ r) (hl : L ≤ r) (hrR : r ≤ R) (hK : 0 ≤ K)
    (a b c s d : Ω → ℝ) (p C : J → Ω → ℝ)
    (ha : μ.E a < 1) (hb : 0 ≤ μ.E b) (hab : μ.E b ≤ μ.E a)
    (hp : ∀ j, 0 ≤ μ.E (p j)) (hc : ∀ j, 0 ≤ μ.E (C j))
    (ratio : r = (μ.E a-μ.E b)/(1-μ.E b))
    (mass : ∑ j, μ.E (p j) = 1 - μ.E a - μ.E b)
    (mean : ∑ j, (μ.E (C j) - μ.E d) = 0)
    (cert : ∀ i z, z = L ∨ z = R →
      Mix.score m v t l n R (a i) (b i) (c i) (d i)
      (fun j => p j i-s i) (fun j => C j i-d i) z ≤ -1/125)
    (f g : Y → ℝ) (k : J → Y → ℝ)
    (first : dist g f ≤ μ.E c*K) (next : ∀ j, dist (k j) f ≤ μ.E (C j)*K) :
    dist (fun y => (μ.E b*g y+∑ j, μ.E (p j)*k j y)/(1-μ.E a))
      (fun y => (μ.E a*f y+∑ j, μ.E (p j)*k j y)/(1-μ.E b)) ≤ 124/125*K := by
  have rat : μ.E a = r+(1-r)*μ.E b := by
    have tmp := (eq_div_iff (sub_pos.mpr (hab.trans_lt ha)).ne').mp ratio
    linarith
  have bound := μ.contraction m v t l n r R hm hn hr hrR a b c s d p C
    (hb.trans hab) ha rat mass mean (sum_nonneg fun j _ => mul_nonneg (hp j) (hc j))
    (fun i => Mix.endpoints _ _ _ _ _ _ _ _ _ _ _ _ L r hm hl hrR
      (cert i L (.inl rfl)) (cert i R (.inr rfl)))
  refine (comparison _ _ _ f g k ha hb hab hp mass).trans ?_
  rw [← ratio]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hK)
  rw [div_mul_eq_mul_div, add_mul, mul_assoc, mul_assoc r, sum_mul]
  refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left first hb)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hr)) (sub_pos.mpr ha).le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (next j) (hp j)

end
end PC000657.Edge
#print axioms PC000657.Edge.charge
#print axioms PC000657.Edge.combine

-- EdgePins.lean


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

-- EdgeDelete.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {L U : Finset Vertex}

def allowed (p : Pins L) (v : L) (c : Fin 5) :=
  ∀ y : exterior L, latticeDistance v.val y.val = 1 → c ≠ p v y

def after (p : Pins L) (v : L) (c : Fin 5) : Pins (L.erase v.val) :=
  fun i y => if e : y.val = v.val then c else
    p ⟨i.val,mem_of_mem_erase i.property⟩
      ⟨y.val,fun h => y.property.1 (mem_erase.mpr ⟨e,h⟩), by
        obtain ⟨x,hx,hxy⟩ := y.property.2
        exact ⟨x,mem_of_mem_erase hx,hxy⟩⟩

def grow (v : L) (c : Fin 5) (r : Coloring (L.erase v.val)) : Coloring L :=
  fun i => if h : i.val = v.val then c else r ⟨_,mem_erase.mpr ⟨h,i.property⟩⟩

theorem grown (v : L) (c : Fin 5) (r : Coloring (L.erase v.val)) :
    proj (erase_subset v.val L) (grow v c r) = r := by
  funext i
  simp [proj,restrict₂,grow,(mem_erase.mp i.property).1]

theorem remove (p : Pins L) (v : L) (σ : Coloring L) (h : valid p σ) :
    valid (after p v (σ v)) (proj (erase_subset v.val L) σ) := by
  constructor
  · exact fun i j e => h.1 _ _ e
  intro i y e
  unfold after
  split
  · rename_i eq
    rw [eq] at e
    exact h.1 _ v e
  · exact h.2 _ _ e

theorem restore (p : Pins L) (v : L) (c : Fin 5) (hc : allowed p v c)
    (r : Coloring (L.erase v.val)) (hr : valid (after p v c) r) :
    valid p (grow v c r) := by
  have cross (i : L) (hi : i.val ≠ v.val) (e : latticeDistance i.val v.val = 1) :
      r ⟨_,mem_erase.mpr ⟨hi,i.property⟩⟩ ≠ c := by
    have hm := mem_erase.mpr ⟨hi,i.property⟩
    let y : exterior (L.erase v.val) :=
      ⟨v.val,notMem_erase _ _,i.val,hm,e⟩
    simpa [after,y] using hr.2 ⟨_,hm⟩ y e
  constructor
  · intro i j e
    unfold grow
    split <;> split
    · rename_i h k
      simp [h,k,latticeDistance] at e
    · rename_i h k
      rw [h] at e
      exact (cross j k (Strip.rev e)).symm
    · rename_i h k
      rw [k] at e
      exact cross i h e
    · exact hr.1 _ _ e
  intro i y e
  unfold grow
  split
  · rename_i h
    obtain rfl := Subtype.ext h
    exact hc y e
  · rename_i h
    have hm := mem_erase.mpr ⟨h,i.property⟩
    let z : exterior (L.erase v.val) :=
      ⟨y.val, fun hy => y.property.1 (mem_of_mem_erase hy),i.val,hm,e⟩
    have ne : y.val ≠ v.val := fun he => y.property.1 (he.symm ▸ v.property)
    simpa [after,z,ne] using hr.2 ⟨_,hm⟩ z e


/-- Fixing the color at v gives an exact bijection preserving every event
on the remaining vertices, even with inconsistent pins on incident edges. -/
theorem delete_count (p : Pins L) (v : L) (c : Fin 5) (hc : allowed p v c)
    (P : Coloring (L.erase v.val) → Prop) [DecidablePred P] :
    (((configurations p).filter fun σ => σ v = c).filter fun σ =>
      P (proj (erase_subset v.val L) σ)).card =
      ((configurations (after p v c)).filter P).card := by
  classical
  have mem (q : Pins L) (σ : Coloring L) : σ ∈ configurations q ↔ valid q σ := by
    simp [configurations]
  apply card_bij (fun σ _ => proj (erase_subset v.val L) σ)
  · intro σ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hconf,eq⟩ := mem_filter.mp h
    subst c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,remove p v σ ((mem p σ).mp hconf)⟩,he⟩
  · intro σ hs τ ht eq
    funext i
    by_cases hi : i.val = v.val
    · have e : i = v := Subtype.ext hi
      rw [e]
      exact (mem_filter.mp (mem_filter.mp hs).1).2.trans
        (mem_filter.mp (mem_filter.mp ht).1).2.symm
    exact congrFun eq ⟨_,mem_erase.mpr ⟨hi,i.property⟩⟩
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    refine ⟨grow v c r,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem _ _).mpr
      (restore p v c hc r (mem_filter.mp hr).2),by simp [grow]⟩,?_⟩,grown ..⟩
    rwa [grown]


def rootMass (p : Pins L) (v : L) (c : Fin 5) : ℝ :=
  ((configurations p).filter (fun σ => σ v = c)).card / ((configurations p).card : ℝ)

/-- The actual observation law is the mixture of deleted-region laws.
Zero-probability colors require no choice of conditional distribution. -/
theorem disintegrate (p : Pins L) (v : L) (h : U ⊆ L.erase v.val) (η : Coloring U) :
    law (h.trans (erase_subset v.val L)) p η =
      ∑ c, rootMass p v c * law h (after p v c) η := by
  classical
  let ev (σ : Coloring L) := proj (h.trans (erase_subset v.val L)) σ = η
  have one (c : Fin 5) : rootMass p v c * law h (after p v c) η =
      ((((configurations p).filter ev).filter fun σ => σ v = c).card : ℝ) /
      (configurations p).card := by
    unfold rootMass law
    rw [filter_comm ev]
    by_cases hn : ((configurations p).filter fun σ => σ v = c).Nonempty
    · have hc : allowed p v c := by
        obtain ⟨σ,hs⟩ := hn
        obtain ⟨hconf,eq⟩ := mem_filter.mp hs
        subst c
        exact (show valid p σ from (mem_filter.mp hconf).2).2 v
      have card := delete_count p v c hc (fun _ => True)
      simp only [filter_true] at card
      have eq := delete_count p v c hc (fun r => proj h r = η)
      have pos := card_pos.mpr hn
      rw [card] at pos
      rw [card,div_mul_eq_mul_div,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne'),← eq]
      rfl
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp
  simp only [one,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  rfl

/-- Deleting the changed vertex erases every difference between the two
pin assignments when both laws expose the same color. -/
theorem after_eq (p q : Pins L) (v : L) (hp : One v.val p q)
    (h : U ⊆ L.erase v.val) (c : Fin 5) :
    law h (after p v c) = law h (after q v c) := by
  apply same
  intro i z e
  unfold after
  split
  · rfl
  · by_contra ne
    obtain ⟨_,_,agree⟩ := hp
    exact (mem_erase.mp i.property).1 (agree _ _ e ne).1

/-- Telescope a change of exposed color, paying once per active neighbor. -/
theorem switchBound (p : Pins L) (v : L) (h : U ⊆ L.erase v.val) (c d : Fin 5)
    (K : ℝ) (bound : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 →
      ∀ a b : Pins (L.erase v.val), One x a b → dist (law h a) (law h b) ≤ K) :
    dist (law h (after p v c)) (law h (after p v d)) ≤
      (((L.erase v.val).filter (fun x => latticeDistance x v.val = 1)).card : ℝ)*K := by
  classical
  let M := L.erase v.val
  let T := M.filter (fun x => latticeDistance x v.val = 1)
  let mix (S : Finset Vertex) : Pins M :=
    fun i => if i.val ∈ S then after p v d i else after p v c i
  have start : mix ∅ = after p v c := by funext i; simp [mix]
  have stop : law h (mix T) = law h (after p v d) := by
    apply same
    intro i z e
    unfold mix
    split
    · rfl
    · rename_i hn
      have ne : z.val ≠ v.val := fun eq =>
        hn (mem_filter.mpr ⟨i.property,by rw [← eq]; exact e⟩)
      simp [after,ne]
  have chain (S : Finset Vertex) (sub : S ⊆ T) :
      dist (law h (mix ∅)) (law h (mix S)) ≤ S.card*K := by
    induction S using Finset.induction_on with
    | empty => simp [dist]
    | @insert x S hx ih =>
      obtain ⟨hm,he⟩ := mem_filter.mp (sub (mem_insert_self x S))
      have step : One x (mix S) (mix (insert x S)) := by
        refine ⟨⟨v.val,notMem_erase _ _,x,hm,he⟩,he,?_⟩
        intro i z _ ne
        have eq : i.val = x := by
          by_contra no
          apply ne
          simp [mix,no]
        refine ⟨eq,Subtype.ext ?_⟩
        change z.val = v.val
        by_contra no
        apply ne
        simp [mix,eq,hx,after,no]
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (triangle _ (law h (mix S)) _).trans
        (add_le_add (ih ((subset_insert _ _).trans sub)) (bound x hm he _ _ step))
  have result := chain T (Subset.refl _)
  rw [start,stop] at result
  exact result

end
end PC000657.Edge
#print axioms PC000657.Edge.delete_count
#print axioms PC000657.Edge.disintegrate
#print axioms PC000657.Edge.after_eq
#print axioms PC000657.Edge.switchBound

-- EdgeMass.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {L U : Finset Vertex}

theorem feasible (p : Pins L) : (configurations p).Nonempty := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with h|⟨x,hx⟩
    · subst L
      refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
      · intro i; exact False.elim (notMem_empty _ i.property)
      · intro i; exact False.elim (notMem_empty _ i.property)
    let v : L := ⟨x,hx⟩
    obtain ⟨c,hc⟩ := Strip.spare x (fun y => if h : y ∈ exterior L then p v ⟨y,h⟩ else 0)
    have allow : allowed p v c := by
      intro y e
      simpa [y.property] using hc y.val e
    obtain ⟨r,hr⟩ := ih _ (erase_ssubset hx) (after p v c)
    exact ⟨grow v c r,mem_filter.mpr ⟨mem_univ _,restore p v c allow r (mem_filter.mp hr).2⟩⟩

theorem root_total (p : Pins L) (v : L) : ∑ c, rootMass p v c = 1 := by
  simp only [rootMass,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr (feasible p)).ne')

def AtEdge (v : L) (y : exterior L) (p q : Pins L) : Prop :=
  latticeDistance v.val y.val = 1 ∧
  ∀ (x : L) (z : exterior L), latticeDistance x.val z.val = 1 →
    p x z ≠ q x z → x.val = v.val ∧ z = y

theorem AtEdge.flip {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q) :
    AtEdge v y q p := ⟨e.1,fun i j h ne => e.2 i j h ne.symm⟩

theorem transfer {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (σ : Coloring L) (hs : σ ∈ configurations q) (ok : σ v ≠ p v y) :
    σ ∈ configurations p := by
  classical
  have h : valid q σ := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_univ _,h.1,?_⟩
  intro i j hij
  by_cases same : p i j = q i j
  · rw [same]; exact h.2 _ _ hij
  obtain ⟨hi,hj⟩ := e.2 i j hij same
  rwa [show i = v from Subtype.ext hi,hj]

def delta (p q : Pins L) (v : L) (c : Fin 5) := rootMass p v c - rootMass q v c

theorem positive {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card)
    (c : Fin 5) (ne : c ≠ p v y) : 0 ≤ delta p q v c := by
  apply sub_nonneg.mpr
  unfold rootMass
  refine div_le_div₀ (Nat.cast_nonneg _) ?_ (by exact_mod_cast card_pos.mpr (feasible p))
    (by exact_mod_cast order)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  obtain ⟨hs,hc⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨transfer e σ hs (hc.symm ▸ ne),hc⟩

def loss (p q : Pins L) : ℝ := by
  classical
  exact 1 - ((configurations p ∩ configurations q).card : ℝ) /
    max ((configurations p).card : ℝ) ((configurations q).card : ℝ)

theorem loss_symm (p q : Pins L) : loss p q = loss q p := by
  unfold loss
  rw [inter_comm,max_comm]

theorem lost_mass {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card) :
    ∑ c ∈ univ.erase (p v y), delta p q v c = loss p q := by
  classical
  have no (σ : Coloring L) (h : σ ∈ configurations p) : σ v ≠ p v y :=
    (show valid p σ from (mem_filter.mp h).2).2 v y e.1
  have zero : rootMass p v (p v y) = 0 := by
    have empty : ((configurations p).filter fun σ => σ v = p v y) = ∅ :=
      filter_eq_empty_iff.mpr no
    simp [rootMass,empty]
  have total : ∑ c, delta p q v c = 0 := by
    simp only [delta,sum_sub_distrib,root_total,sub_self]
  rw [← sum_erase_add _ _ (mem_univ (p v y)),show delta p q v (p v y) = 0 - rootMass q v (p v y) by unfold delta; rw [zero]] at total
  have eq : (configurations q).filter (fun σ => ¬ σ v = p v y) =
      configurations p ∩ configurations q := by
    ext σ
    rw [mem_filter,mem_inter]
    exact ⟨fun h => ⟨transfer e σ h.1 h.2,h.1⟩, fun h => ⟨h.2,no _ h.1⟩⟩
  have card := card_filter_add_card_filter_not (s := configurations q)
    (fun σ => σ v = p v y)
  rw [eq] at card
  have pos : (0:ℝ) < (configurations q).card := by exact_mod_cast card_pos.mpr (feasible q)
  have frac : rootMass q v (p v y) = loss p q := by
    unfold loss rootMass
    rw [max_eq_right (by exact_mod_cast order),eq_sub_iff_add_eq,← add_div,
      ← Nat.cast_add,card,div_self pos.ne']
  rw [← frac]
  linarith only [total]

/-- Exact centered expansion of the original joint marginals. -/
theorem centered_law (p q : Pins L) (v : L) (hp : One v.val p q)
    (h : U ⊆ L.erase v.val) (b : Fin 5) (η : Coloring U) :
    law (h.trans (erase_subset v.val L)) p η - law (h.trans (erase_subset v.val L)) q η =
    ∑ c ∈ univ.erase b, delta p q v c *
      (law h (after p v c) η - law h (after p v b) η) := by
  let F := fun c => law h (after p v c) η
  have total : ∑ c, delta p q v c = 0 := by
    simp only [delta,sum_sub_distrib,root_total,sub_self]
  rw [disintegrate p v h,disintegrate q v h]
  simp only [← after_eq p q v hp h]
  change _ = ∑ c ∈ univ.erase b, delta p q v c * (F c - F b)
  have eq : (∑ c ∈ univ.erase b, delta p q v c * (F c - F b)) =
      ∑ c, delta p q v c * (F c - F b) := by
    rw [← sum_erase_add _ _ (mem_univ b)]
    simp
  rw [eq]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,zero_mul,sub_zero]
  simp only [delta,sub_mul,sum_sub_distrib,F]


theorem ordered_bound {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card)
    (h : U ⊆ L.erase v.val) :
    dist (law (h.trans (erase_subset v.val L)) p) (law (h.trans (erase_subset v.val L)) q) ≤
      ∑ c ∈ univ.erase (p v y), delta p q v c *
        dist (law h (after p v c)) (law h (after p v (p v y))) := by
  let b := p v y
  let F := fun c => law h (after p v c)
  have pt (η : Coloring U) :
      |law (h.trans (erase_subset v.val L)) p η - law (h.trans (erase_subset v.val L)) q η| ≤
        ∑ c ∈ univ.erase b, delta p q v c * |F c η - F b η| := by
    rw [centered_law p q v ⟨y,e⟩ h b]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro c hc
    rw [abs_mul,abs_of_nonneg (positive e order c (mem_erase.mp hc).1)]
  unfold dist
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun η _ => pt η)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum,mul_left_comm _ (1/2 : ℝ),F,b]
  exact le_rfl

def degree (L : Finset Vertex) (x : Vertex) :=
  ((L.erase x).filter (fun z => latticeDistance z x = 1)).card

theorem child_bound (v : L) (p q : Pins L) (e : One v.val p q)
    (h : U ⊆ L.erase v.val) (K : ℝ)
    (bound : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 →
      ∀ a b : Pins (L.erase v.val), One x a b → dist (law h a) (law h b) ≤ K) :
    dist (law (h.trans (erase_subset v.val L)) p) (law (h.trans (erase_subset v.val L)) q) ≤
      loss p q * degree L v.val * K := by
  obtain ⟨y,ey⟩ := e
  have aux (a b : Pins L) (ee : AtEdge v y a b)
      (ord : (configurations a).card ≤ (configurations b).card) :
      dist (law (h.trans (erase_subset v.val L)) a) (law (h.trans (erase_subset v.val L)) b) ≤
        loss a b * degree L v.val * K := by
    refine (ordered_bound ee ord h).trans ?_
    rw [← lost_mass ee ord,mul_assoc,sum_mul]
    refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
      (switchBound a v h c (a v y) K bound) (positive ee ord c (mem_erase.mp hc).1)
  rcases le_total (configurations p).card (configurations q).card with ord|ord
  · exact aux p q ey ord
  rw [loss_symm]
  have sym (a b : Coloring U → ℝ) : dist a b = dist b a := by
    unfold dist
    exact congrArg _ (sum_congr rfl fun _ _ => abs_sub_comm ..)
  rw [sym]
  exact aux q p (AtEdge.flip ey) ord

end
end PC000657.Edge
#print axioms PC000657.Edge.feasible
#print axioms PC000657.Edge.lost_mass
#print axioms PC000657.Edge.ordered_bound
#print axioms PC000657.Edge.child_bound

-- EdgeCavity.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex}

def released (p q : Pins L) := configurations p ∪ configurations q

def cavity (p q : Pins L) (v : L) (c : Fin 5) : ℝ :=
  (((released p q).filter (fun σ => σ v = c)).card : ℝ) / (released p q).card

theorem release_pos (p q : Pins L) : (0:ℝ) < (released p q).card := by
  exact_mod_cast card_pos.mpr ((feasible p).mono (subset_union_left (s₂ := configurations q)))

theorem cavity_symm (p q : Pins L) : cavity p q = cavity q p := by
  unfold cavity released
  rw [union_comm]

variable {v : L} {y : exterior L} {p q : Pins L}

theorem released_filter (e : AtEdge v y p q) :
    (released p q).filter (fun σ => ¬ σ v = p v y) = configurations p := by
  ext σ
  rw [mem_filter,released,mem_union]
  constructor
  · rintro ⟨h|h,ne⟩
    · exact h
    exact transfer e σ h ne
  intro h
  exact ⟨.inl h,(show valid p σ from (mem_filter.mp h).2).2 v y e.1⟩

theorem avoid_fraction (e : AtEdge v y p q) :
    1 - cavity p q v (p v y) = (configurations p).card / ((released p q).card : ℝ) := by
  have count := card_filter_add_card_filter_not (s := released p q) (fun σ => σ v = p v y)
  rw [released_filter e] at count
  unfold cavity
  rw [sub_eq_iff_eq_add, add_comm, ← add_div, ← Nat.cast_add,count,div_self (release_pos p q).ne']

theorem cavity_lt (e : AtEdge v y p q) : cavity p q v (p v y) < 1 := by
  apply sub_pos.mp
  rw [avoid_fraction e]
  exact div_pos (by exact_mod_cast card_pos.mpr (feasible p)) (release_pos p q)

theorem cavity_order (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card) :
    cavity p q v (q v y) ≤ cavity p q v (p v y) := by
  have h := avoid_fraction e.flip
  rw [cavity_symm q p,show released q p = released p q from union_comm _ _] at h
  have cmp := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr order)
    (release_pos p q).le
  linarith only [h,avoid_fraction e,cmp]

theorem conditioned (e : AtEdge v y p q) (c : Fin 5) (ne : c ≠ p v y) :
    rootMass p v c = cavity p q v c / (1-cavity p q v (p v y)) := by
  have eq : (configurations p).filter (fun σ => σ v = c) =
      (released p q).filter (fun σ => σ v = c) := by
    rw [← released_filter e]
    ext σ
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ne⟩,h.2⟩⟩
  rw [avoid_fraction e]
  unfold rootMass cavity
  rw [eq,div_div_div_cancel_right₀ (release_pos p q).ne']

def other (a b : Fin 5) := (univ.erase a).erase b

theorem mismatch (e : AtEdge v y p q) (ne : p v y ≠ q v y) (B : Fin 5 → ℝ) :
    ∑ c ∈ univ.erase (p v y), delta p q v c * B c =
    (cavity p q v (q v y) * B (q v y) +
      (cavity p q v (p v y)-cavity p q v (q v y))/(1-cavity p q v (q v y)) *
        ∑ c ∈ other (p v y) (q v y), cavity p q v c * B c) /
      (1-cavity p q v (p v y)) := by
  have ha := sub_pos.mpr (cavity_lt e)
  have hb := sub_pos.mpr (cavity_lt e.flip)
  rw [cavity_symm q p] at hb
  have zero : rootMass q v (q v y) = 0 := by
    have no (σ : Coloring L) (hs : σ ∈ configurations q) : σ v ≠ q v y :=
      (show valid q σ from (mem_filter.mp hs).2).2 v y e.1
    simp [rootMass,filter_eq_empty_iff.mpr no]
  have first : delta p q v (q v y) = cavity p q v (q v y)/(1-cavity p q v (p v y)) := by
    rw [delta,zero,sub_zero,conditioned e _ ne.symm]
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),first,
    add_comm,add_div,div_mul_eq_mul_div]
  congr 1
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro c hc
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hc
  rw [delta,conditioned e _ (mem_erase.mp h₂).1,conditioned e.flip _ h₁,cavity_symm q p]
  field_simp
  ring

theorem cavity_total (p q : Pins L) (v : L) : ∑ c, cavity p q v c = 1 := by
  simp only [cavity, ← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  exact div_self (release_pos p q).ne'

theorem other_mass (p q : Pins L) (v : L) {a b : Fin 5} (ne : a ≠ b) :
    ∑ j ∈ other a b, cavity p q v j = 1-cavity p q v a-cavity p q v b := by
  have h := cavity_total p q v
  rw [← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)] at h
  unfold other
  linarith only [h]

theorem drop_zero (p q : Pins L) (v : L) (a b : Fin 5) (I : Finset (Fin 5))
    (sub : I ⊆ other a b)
    (support : ∀ j ∈ other a b, j ∉ I → cavity p q v j = 0) (F : Fin 5 → ℝ) :
    (∑ j ∈ other a b, cavity p q v j * F j) =
      ∑ j : I, cavity p q v j.val * F j.val := by
  rw [← sum_subset sub (fun j hj hn => by rw [support j hj hn,zero_mul])]
  exact (sum_attach I (fun j => cavity p q v j * F j)).symm

end
end PC000657.Edge
#print axioms PC000657.Edge.mismatch
#print axioms PC000657.Edge.other_mass

-- EdgeBudget.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {L M U : Finset Vertex}

/-- A route is a sequence of individual switches around the deleted vertex.
Its price depends only on partition counts and degrees. -/
def Route (v : Vertex) (a b : Pins M) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (P : ℕ → Pins M) (x : ℕ → Vertex),
    P 0 = a ∧ (∀ i j, latticeDistance i.val j.val = 1 → P n i j = b i j) ∧
    (∀ i < n, x i ∈ M ∧ latticeDistance (x i) v = 1 ∧ One (x i) (P i) (P (i+1))) ∧
    (∑ i ∈ range n, loss (P i) (P (i+1)) * degree M (x i)) ≤ B

def Budget (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ B : Fin 5 → ℝ,
    (∀ c, c ≠ p v y → 0 < delta p q v c →
      Route v.val (after p v c) (after p v (p v y)) (B c)) ∧
    (∑ c ∈ univ.erase (p v y), delta p q v c * B c) ≤ 124/125

def CountBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card → Budget p q v y

theorem two_hops (v x z : Vertex) (hx : latticeDistance x v = 1)
    (hz : latticeDistance z x = 1) (ne : z ≠ v) : latticeDistance v z = 2 := by
  rw [Ne,Prod.ext_iff] at ne
  unfold latticeDistance at *
  omega

theorem along {v : Vertex} {a b : Pins M} {B : ℝ} (route : Route v a b B)
    (absent : v ∉ M) (h : U ⊆ M) (far : ∀ x ∈ U, 2 ≤ latticeDistance v x)
    (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ {N : Finset Vertex} (sub : U ⊆ N), N ⊆ M → ∀ w ∈ N,
        latticeDistance v w = 2 → ∀ r s : Pins N, One w r s →
        dist (law sub r) (law sub s) ≤ K) :
    dist (law h a) (law h b) ≤ B*K := by
  obtain ⟨n,P,x,rfl,stop,steps,cost⟩ := route
  rw [← same h (P n) b stop]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost hK)
  rw [sum_mul]
  refine path n (fun i => law h (P i))
    (fun i => loss (P i) (P (i+1)) * degree M (x i) * K) ?_
  intro i hi
  obtain ⟨hm,hx,e⟩ := steps i hi
  have sub : U ⊆ M.erase (x i) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,h hz⟩
    intro eq
    subst z
    have := far _ hz
    rw [Strip.rev hx] at this
    omega
  apply child_bound ⟨x i,hm⟩ _ _ e sub K
  intro z hz adj
  have ne : z ≠ v := fun eq => absent (eq ▸ mem_of_mem_erase hz)
  exact bound sub (erase_subset ..) z hz (two_hops v (x i) z hx adj ne)

theorem twoStep_of_counts (counts : CountBound) : TwoStep := by
  intro L U h v hv p q edge far K hK bound
  let i : L := ⟨v,hv⟩
  have sub : U ⊆ L.erase v := by
    intro x hx
    refine mem_erase.mpr ⟨?_,h hx⟩
    intro eq
    subst x
    have := far v hx
    simp [latticeDistance] at this
  obtain ⟨y,ey⟩ := edge
  have aux (a b : Pins L) (e : AtEdge i y a b)
      (ord : (configurations a).card ≤ (configurations b).card) :
      dist (law h a) (law h b) ≤ 124/125*K := by
    obtain ⟨B,routes,cost⟩ := counts i y a b e ord
    refine (ordered_bound e ord sub).trans (le_trans ?_ (mul_le_mul_of_nonneg_right cost hK))
    rw [sum_mul]
    apply sum_le_sum
    intro c hc
    have ne := (mem_erase.mp hc).1
    rcases (positive e ord c ne).eq_or_lt with zero|pos
    · rw [← zero,zero_mul,zero_mul,zero_mul]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pos.le
    apply along (routes c ne pos) (notMem_erase _ _) sub far K hK
    intro N hN smaller
    exact bound hN (smaller.trans (erase_subset ..))
  rcases le_total (configurations p).card (configurations q).card with le|le
  · exact aux p q ey le
  have sym : dist (law h p) (law h q) = dist (law h q) (law h p) := by
    unfold dist
    exact congrArg _ (sum_congr rfl fun _ _ => abs_sub_comm ..)
  rw [sym]
  exact aux q p (AtEdge.flip ey) le

theorem joint_of_counts (counts : CountBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_twoStep (twoStep_of_counts counts)

end
end PC000657.Edge
#print axioms PC000657.Edge.twoStep_of_counts
#print axioms PC000657.Edge.joint_of_counts

-- EdgeOrder.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {L : Finset Vertex}

/-- An order may repeat a child. Only active neighbors can be listed and
all of them must be covered. No artificial neighbor for the empty case. -/
structure Schedule (v : L) where
  n : ℕ
  site : ℕ → Vertex
  hit : ∀ i < n, site i ∈ L.erase v.val ∧ latticeDistance (site i) v.val = 1
  covers : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 → ∃ i < n, site i = x

namespace Schedule
variable {v : L} (s : Schedule v) (p : Pins L) (c b : Fin 5)

def state (j : ℕ) : Pins (L.erase v.val) := by
  classical
  exact fun x => if ∃ i < j, s.site i = x.val then after p v b x else after p v c x

def cost : ℝ :=
  ∑ i ∈ range s.n, loss (s.state p c b i) (s.state p c b (i+1)) *
    degree (L.erase v.val) (s.site i)

theorem route : Route v.val (after p v c) (after p v b) (s.cost p c b) := by
  classical
  refine ⟨s.n,s.state p c b,s.site,?_,?_,?_,le_rfl⟩
  · funext i
    simp [state]
  · intro i z e
    unfold state
    split
    · rfl
    · rename_i hn
      have ne : z.val ≠ v.val := fun eq =>
        hn (s.covers _ i.property (by rw [eq] at e; exact e))
      simp [after,ne]
  intro j hj
  obtain ⟨hm,he⟩ := s.hit j hj
  refine ⟨hm,he,⟨v.val,notMem_erase _ _,s.site j,hm,he⟩,he,?_⟩
  intro i z _ ne
  constructor
  · by_contra no
    have eq : (∃ a < j+1, s.site a = i.val) ↔ ∃ a < j, s.site a = i.val := by
      constructor
      · rintro ⟨a,ha,h⟩
        have na : a ≠ j := by rintro rfl; exact no h.symm
        exact ⟨a,by omega,h⟩
      · rintro ⟨a,ha,h⟩
        exact ⟨a,by omega,h⟩
    apply ne
    simp only [state,eq]
  · apply Subtype.ext
    change z.val = v.val
    by_contra no
    apply ne
    unfold state
    split <;> split <;> simp [after,no]

/-- An order of cost at most the weighted average exists for each
mismatch. The choice can depend on the mismatch. -/
theorem of_average {O : Type} [Fintype O] (ν : Mix O) (orders : O → Schedule v)
    {B : ℝ} (avg : ν.E (fun o => (orders o).cost p c b) ≤ B) :
    Route v.val (after p v c) (after p v b) B := by
  classical
  have ne : (univ : Finset O).Nonempty := by
    by_contra h
    have z := ν.norm
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at z
    norm_num at z
  obtain ⟨o,_,low⟩ := exists_min_image univ (fun i => (orders i).cost p c b) ne
  have cmp := ν.mono (f := fun _ => (orders o).cost p c b)
    (g := fun i => (orders i).cost p c b) (fun i => low i (mem_univ i))
  rw [Mix.const] at cmp
  obtain ⟨n,P,x,a,d,h,t⟩ := (orders o).route p c b
  exact ⟨n,P,x,a,d,h,t.trans (cmp.trans avg)⟩
end Schedule
end
end PC000657.Edge
#print axioms PC000657.Edge.Schedule.of_average

-- EdgeCost.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L M : Finset Vertex} {W O : Type} [Fintype W] [Fintype O]

/-- Each switch has three counts measured against one common denominator. -/
structure StepData (W : Type) where
  x : W → ℝ
  y : W → ℝ
  m : W → ℝ

namespace StepData
variable (D : StepData W)
def represents (μ : Mix W) (Z : ℝ) (a b : Pins M) : Prop :=
  (∀ i, 0 ≤ D.m i) ∧
  μ.E D.x = (configurations a).card / Z ∧
  μ.E D.y = (configurations b).card / Z ∧
  μ.E D.m = (configurations a ∩ configurations b).card / Z

def upper (u : ℝ) (i : W) :=
  1 - 2*u*Real.sqrt (D.m i) + u^2*max (D.x i) (D.y i)

theorem estimate (μ : Mix W) (u Z : ℝ) (hz : 0 < Z) (a b : Pins M)
    (data : D.represents μ Z a b) : loss a b ≤ μ.E (D.upper u) := by
  obtain ⟨pos,xx,yy,mm⟩ := data
  have den : 0 < max (μ.E D.x) (μ.E D.y) := by
    apply lt_of_lt_of_le _ (le_max_left ..)
    rw [xx]
    exact div_pos (by exact_mod_cast card_pos.mpr (feasible a)) hz
  have h := μ.envelope D.m D.x D.y u pos den
  have mx (A B : ℝ) : max (A/Z) (B/Z) = max A B / Z := by
    rcases le_total A B with e|e
    · rw [max_eq_right e,max_eq_right (div_le_div_of_nonneg_right e hz.le)]
    · rw [max_eq_left e,max_eq_left (div_le_div_of_nonneg_right e hz.le)]
  rw [xx,yy,mm,mx,div_div_div_cancel_right₀ hz.ne'] at h
  exact h
end StepData

theorem Mix.exchange (μ : Mix W) (ν : Mix O) (f : O → W → ℝ) :
    ν.E (fun o => μ.E (f o)) = μ.E (fun i => ν.E (fun o => f o i)) := by
  unfold Mix.E
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun o _ => mul_left_comm _ _ _

theorem Mix.over_range (μ : Mix W) (n : ℕ) (f : ℕ → W → ℝ) :
    μ.E (fun i => ∑ j ∈ range n, f j i) = ∑ j ∈ range n, μ.E (f j) := by
  simp only [Mix.E,mul_sum]
  exact sum_comm

variable {v : L}

def StepRows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (C : W → ℝ) : Prop :=
  ∃ (u : ℝ) (D : O → ℕ → StepData W),
    (∀ o j, j < (orders o).n → (D o j).represents μ Z
      ((orders o).state p c b j) ((orders o).state p c b (j+1))) ∧
    (∀ i, ν.E (fun o => ∑ j ∈ range (orders o).n,
      (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper u i) ≤ C i)

theorem cost_of_rows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (hz : 0 < Z) (C : W → ℝ)
    (data : StepRows μ ν orders p c b Z C) :
    ν.E (fun o => (orders o).cost p c b) ≤ μ.E C := by
  obtain ⟨u,D,rep,upper⟩ := data
  let F (o : O) (j : ℕ) (i : W) :=
    (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper u i
  let G (o : O) (i : W) := ∑ j ∈ range (orders o).n, F o j i
  refine le_trans ?_ (μ.mono (f := fun i => ν.E (fun o => G o i)) upper)
  rw [← Mix.exchange μ ν G]
  apply ν.mono
  intro o
  unfold G Schedule.cost
  rw [Mix.over_range]
  apply sum_le_sum
  intro j hj
  unfold F
  rw [Mix.scale,mul_comm]
  exact mul_le_mul_of_nonneg_left ((D o j).estimate μ u Z hz _ _
    (rep o j (mem_range.mp hj))) (Nat.cast_nonneg _)

end
end PC000657.Edge
#print axioms PC000657.Edge.cost_of_rows

-- EdgeBridge.lean

namespace PC000657.Edge
open Finset
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def imbalance (p q : Pins L) (v : L) (y : exterior L) : ℝ :=
  (cavity p q v (p v y) - cavity p q v (q v y)) / (1-cavity p q v (q v y))

/-- The interface between the finite rows and actual lattice counts.
Every switched subset uses the same cavity denominator and mixing law. -/
def HasRows (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ (W O : ℕ) (μ : Mix (Fin W)) (ν : Mix (Fin O)) (orders : Fin O → Schedule v)
    (I : Finset (Fin 5)) (z C : Fin 5 → Fin W → ℝ) (s d : Fin W → ℝ)
    (m u t l n lo R : ℝ),
    I ⊆ other (p v y) (q v y) ∧
    (∀ j ∈ other (p v y) (q v y), j ∉ I → cavity p q v j = 0) ∧
    (∀ j, μ.E (z j) = cavity p q v j) ∧
    (∀ j ∈ I, 0 ≤ μ.E (C j)) ∧
    (∑ j : I, (μ.E (C j.val) - μ.E d)) = 0 ∧
    0 < m ∧ 0 < n ∧ lo ≤ imbalance p q v y ∧ imbalance p q v y ≤ R ∧
    (∀ i r, r = lo ∨ r = R →
      Mix.score m u t l n R (z (p v y) i) (z (q v y) i) (C (q v y) i) (d i)
        (fun j : I => z j.val i - s i) (fun j : I => C j.val i - d i) r ≤ -1/125) ∧
    (∀ j, j ≠ p v y → 0 < delta p q v j →
      StepRows μ ν orders p j (p v y) (released p q).card (C j))

theorem budget_of_rows (e : AtEdge v y p q) (ne : p v y ≠ q v y)
    (order : (configurations p).card ≤ (configurations q).card)
    (rows : HasRows p q v y) : Budget p q v y := by
  obtain ⟨W,O,μ,ν,orders,I,z,C,s,d,m,u,t,l,n,lo,R,sub,supp,coords,cp,mean,hm,hn,
    left,right,cert,avg⟩ := rows
  refine ⟨fun j => μ.E (C j),fun j hj hd =>
    Schedule.of_average p j (p v y) ν orders
      (cost_of_rows μ ν orders p j (p v y) _ (release_pos p q) _ (avg j hj hd)),?_⟩
  have ha : μ.E (z (p v y)) < 1 := by rw [coords]; exact cavity_lt e
  have hb := cavity_lt e.flip
  rw [cavity_symm q p] at hb
  have den := sub_pos.mpr hb
  have hr : 0 ≤ imbalance p q v y := div_nonneg (sub_nonneg.mpr (cavity_order e order)) den.le
  have hz (j) : 0 ≤ μ.E (z j) := by
    rw [coords]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ratio : μ.E (z (p v y)) = imbalance p q v y +
      (1-imbalance p q v y)*μ.E (z (q v y)) := by
    rw [coords,coords]
    have eq : imbalance p q v y * (1-cavity p q v (q v y)) =
        cavity p q v (p v y)-cavity p q v (q v y) := div_mul_cancel₀ _ den.ne'
    linarith only [eq]
  have mass : ∑ j : I, μ.E (z j.val) = 1-μ.E (z (p v y))-μ.E (z (q v y)) := by
    have eq := drop_zero p q v _ _ I sub supp (fun _ => 1)
    simp only [mul_one,other_mass p q v ne] at eq
    simpa only [coords] using eq.symm
  have bound := μ.contraction m u t l n _ R hm hn hr right
    (z (p v y)) (z (q v y)) (C (q v y)) s d (fun j : I => z j.val)
    (fun j : I => C j.val) (hz _) ha ratio mass mean
    (sum_nonneg fun j _ => mul_nonneg (hz _) (cp _ j.property))
    (fun i => Mix.endpoints _ _ _ _ _ _ _ _ _ _ _ _ lo _ hm left right
      (cert i lo (.inl rfl)) (cert i R (.inr rfl)))
  rw [mismatch e ne,drop_zero p q v _ _ I sub supp]
  simpa only [coords,imbalance] using bound

def children (v : L) := (L.erase v.val).filter fun x => latticeDistance x v.val = 1

def canonical (v : L) : Schedule v := by
  let E := Fintype.equivFin ↥(children v)
  let n := Fintype.card ↥(children v)
  refine ⟨n,fun i => if h : i < n then (E.symm ⟨i,h⟩).val else v.val,?_,?_⟩
  · intro i hi
    rw [dite_eq_left hi]
    exact mem_filter.mp (E.symm ⟨i,hi⟩).property
  · intro x hx e
    let u : ↥(children v) := ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    refine ⟨(E u).val,(E u).isLt,?_⟩
    rw [dite_eq_left (E u).isLt,Fin.eta,E.symm_apply_apply]

theorem leaf_budget (p q : Pins L) (v : L) (y : exterior L)
    (leaves : ∀ x ∈ children v, degree (L.erase v.val) x = 0) : Budget p q v y := by
  refine ⟨fun _ => 0,?_,by simp; norm_num⟩
  intro c _ _
  have eq : (canonical v).cost p c (p v y) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [leaves _ (mem_filter.mpr ((canonical v).hit i (mem_range.mp hi))),Nat.cast_zero,mul_zero]
  rw [← eq]
  exact (canonical v).route p c (p v y)

theorem same_budget (p q : Pins L) (v : L) (y : exterior L)
    (eq : configurations p = configurations q) : Budget p q v y := by
  refine ⟨fun _ => 0,?_,by simp; norm_num⟩
  intro c _ pos
  simp [delta,rootMass,eq] at pos

/-- Only the nontrivial cases of the local row enumeration are required. -/
def RowBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card →
    p v y ≠ q v y → 0 < cavity p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) → HasRows p q v y

theorem counts_of_rows (rows : RowBound) : CountBound := by
  classical
  intro L v y p q e ord
  by_cases same : configurations q ⊆ configurations p
  · exact same_budget p q v y (eq_of_subset_of_card_le same ord).symm
  obtain ⟨σ,hq,hp⟩ := not_subset.mp same
  have eq : σ v = p v y := by
    by_contra no
    exact hp (transfer e σ hq no)
  have ne : p v y ≠ q v y := by
    rw [← eq]
    exact (show valid q σ from (mem_filter.mp hq).2).2 v y e.1
  have pos : 0 < cavity p q v (p v y) := by
    apply div_pos _ (release_pos p q)
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_union_right _ hq,eq⟩⟩
  by_cases active : ∃ x ∈ children v, 0 < degree (L.erase v.val) x
  · exact budget_of_rows e ne ord (rows v y p q e ord ne pos active)
  apply leaf_budget
  intro x hx
  exact Nat.eq_zero_of_not_pos (fun h => active ⟨x,hx,h⟩)

theorem joint_of_rows (rows : RowBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_counts (counts_of_rows rows)

/-- The original existential conclusion with the outstanding input explicit. -/
theorem ssm_of_rows (rows : RowBound) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  conditional (twoStep_of_counts (counts_of_rows rows))

end
end PC000657.Edge
#print axioms PC000657.Edge.budget_of_rows
#print axioms PC000657.Edge.joint_of_rows
#print axioms PC000657.Edge.ssm_of_rows

-- EdgeWords.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def base (p : Pins L) (v : L) : Finset (Coloring (L.erase v.val)) :=
  univ.filter fun r =>
    (∀ i j, latticeDistance i.val j.val = 1 → r i ≠ r j) ∧
    (∀ (i : L.erase v.val) (z : exterior (L.erase v.val)),
      latticeDistance i.val z.val = 1 → z.val ≠ v.val → r i ≠ after p v 0 i z)

abbrev childSub (v : L) : children v ⊆ L.erase v.val := filter_subset _ _

def wordCount (p : Pins L) (v : L) (x : Coloring (children v)) : ℕ :=
  ((base p v).filter fun r => proj (childSub v) r = x).card

def avoids (v : L) (b : Vertex → Fin 5) (x : Coloring (children v)) : Prop :=
  ∀ i, x i ≠ b i.val

/-- A comparison with arbitrary bans on the edges of the deleted root
is a filter of one fixed residual sample space. -/
theorem reban (p : Pins L) (v : L) (b : Vertex → Fin 5) (a : Pins (L.erase v.val))
    (agree : ∀ i z, a i z = after p v (b i.val) i z) :
    configurations a = (base p v).filter fun r => avoids v b (proj (childSub v) r) := by
  ext r
  simp only [configurations,base,mem_filter,mem_univ,true_and,valid]
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨⟨hi,?_⟩,?_⟩
    · intro i z adj ne
      have h := he i z adj
      rw [agree] at h
      simpa [after,ne] using h
    · intro i
      obtain ⟨hm,adj⟩ := mem_filter.mp i.property
      let z : exterior (L.erase v.val) := ⟨v.val,notMem_erase _ _,i.val,hm,adj⟩
      have h := he ⟨_,hm⟩ z adj
      rw [agree] at h
      simpa [after,z,proj,restrict₂] using h
  · rintro ⟨⟨hi,he⟩,ha⟩
    refine ⟨hi,?_⟩
    intro i z adj
    rw [agree]
    by_cases eq : z.val = v.val
    · have ad : latticeDistance i.val v.val = 1 := by rw [eq] at adj; exact adj
      have h := ha ⟨_,mem_filter.mpr ⟨i.property,ad⟩⟩
      simpa [after,eq,proj,restrict₂] using h
    · simpa [after,eq] using he i z adj eq

theorem read_words (p : Pins L) (v : L) (F : Coloring (children v) → Prop) [DecidablePred F] :
    ((base p v).filter fun r => F (proj (childSub v) r)).card =
      ∑ x, if F x then wordCount p v x else 0 := by
  let S := (base p v).filter fun r => F (proj (childSub v) r)
  have eq : ∑ x, (S.filter fun r => proj (childSub v) r = x).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  refine eq.symm.trans (sum_congr rfl ?_)
  intro x _
  by_cases hx : F x
  · rw [ite_eq_left hx]
    unfold wordCount S
    congr 1
    ext r
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2]; exact hx⟩,h.2⟩⟩
  · rw [ite_eq_right hx,card_eq_zero,filter_eq_empty_iff]
    intro r hr e
    exact hx (e ▸ (mem_filter.mp hr).2)


def Schedule.ban (s : Schedule v) (c b : Fin 5) (j : ℕ) (x : Vertex) :=
  if ∃ i < j, s.site i = x then b else c

theorem schedule_filter (s : Schedule v) (p : Pins L) (c b : Fin 5) (j : ℕ) :
    configurations (s.state p c b j) =
      (base p v).filter fun r => avoids v (s.ban c b j) (proj (childSub v) r) := by
  apply reban
  intro i z
  unfold Schedule.state Schedule.ban
  split <;> rfl

theorem switched_count (s : Schedule v) (p : Pins L) (c b : Fin 5) (j : ℕ) :
    (configurations (s.state p c b j)).card =
      ∑ x, if avoids v (s.ban c b j) x then wordCount p v x else 0 := by
  rw [schedule_filter]
  exact read_words p v (avoids v (s.ban c b j))

theorem overlap_count (s : Schedule v) (p : Pins L) (c b : Fin 5) (j k : ℕ) :
    (configurations (s.state p c b j) ∩ configurations (s.state p c b k)).card =
      ∑ x, if avoids v (s.ban c b j) x ∧ avoids v (s.ban c b k) x
        then wordCount p v x else 0 := by
  rw [schedule_filter,schedule_filter,← read_words p v (fun x =>
    avoids v (s.ban c b j) x ∧ avoids v (s.ban c b k) x)]
  congr 1
  ext r
  simp only [mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem after_config (e : AtEdge v y p q) (c : Fin 5) :
    configurations (after p v c) = configurations (after q v c) := by
  have eq (i : L.erase v.val) (z : exterior (L.erase v.val))
      (adj : latticeDistance i.val z.val = 1) : after p v c i z = after q v c i z := by
    unfold after
    split
    · rfl
    · by_contra ne
      exact (mem_erase.mp i.property).1 (e.2 _ _ adj ne).1
  ext r
  simp only [configurations,mem_filter,mem_univ,true_and,valid]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun z =>
    forall_congr' fun adj => by rw [eq i z adj]

theorem released_count (e : AtEdge v y p q) (c : Fin 5)
    (hc : allowed p v c ∨ allowed q v c) :
    ((released p q).filter (fun σ => σ v = c)).card =
      ∑ x, if avoids v (fun _ => c) x then wordCount p v x else 0 := by
  have aux (a d : Pins L) (ad : AtEdge v y a d) (ok : allowed a v c) :
      ((released a d).filter (fun σ => σ v = c)).card = (configurations (after a v c)).card := by
    have eq : (released a d).filter (fun σ => σ v = c) =
        (configurations a).filter (fun σ => σ v = c) := by
      ext σ
      rw [mem_filter,mem_filter,released,mem_union]
      refine ⟨?_,fun h => ⟨Or.inl h.1,h.2⟩⟩
      rintro ⟨ha|hd,eq⟩
      · exact ⟨ha,eq⟩
      exact ⟨transfer ad σ hd (by rw [eq]; exact ok y ad.1),eq⟩
    rw [eq]
    simpa only [filter_true] using delete_count a v c ok (fun _ => True)
  have card : ((released p q).filter (fun σ => σ v = c)).card =
      (configurations (after p v c)).card := by
    rcases hc with h|h
    · exact aux p q e h
    rw [after_config e,show released p q = released q p from union_comm _ _]
    exact aux q p e.flip h
  rw [card,reban p v (fun _ => c) (after p v c) (fun _ _ => rfl)]
  exact read_words p v (avoids v (fun _ => c))

end
end PC000657.Edge
#print axioms PC000657.Edge.switched_count
#print axioms PC000657.Edge.overlap_count
#print axioms PC000657.Edge.released_count

-- EdgeProject.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def usable (p q : Pins L) (v : L) (c : Fin 5) := allowed p v c ∨ allowed q v c

theorem excluded (p q : Pins L) (v : L) (c : Fin 5) (h : ¬usable p q v c) :
    cavity p q v c = 0 := by
  have ok (a : Pins L) (σ : Coloring L) (hs : σ ∈ configurations a) :
      allowed a v (σ v) := (show valid a σ from (mem_filter.mp hs).2).2 v
  have empty : (released p q).filter (fun σ => σ v = c) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro σ hs eq
    subst c
    exact h ((mem_union.mp hs).imp (ok p σ) (ok q σ))
  simp [cavity,empty]

theorem usable_of_delta (c : Fin 5) (pos : 0 < delta p q v c) : usable p q v c := by
  have nn : 0 ≤ rootMass q v c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h : 0 < rootMass p v c := nn.trans_lt (sub_pos.mp pos)
  have ne : ((configurations p).filter (fun σ => σ v = c)).Nonempty := by
    by_contra empty
    simp [rootMass,not_nonempty_iff_eq_empty.mp empty] at h
  obtain ⟨σ,hs⟩ := ne
  obtain ⟨hc,eq⟩ := mem_filter.mp hs
  subst c
  exact Or.inl ((show valid p σ from (mem_filter.mp hc).2).2 v)

abbrev Word {L : Finset Vertex} (v : L) := Coloring (children v)

variable {W O : Type} [Fintype W] [Fintype O]

structure WordMix (p q : Pins L) (v : L) (W : Type) [Fintype W] where
  μ : Mix W
  f : Word v → W → ℝ
  pos : ∀ x i, 0 ≤ f x i
  matchWord : ∀ x, μ.E (f x) = (wordCount p v x : ℝ) / (released p q).card

namespace WordMix
variable (A : WordMix p q v W)

def read (F : Word v → Prop) [DecidablePred F] (i : W) :=
  ∑ x, if F x then A.f x i else 0

theorem read_eq (F : Word v → Prop) [DecidablePred F] :
    A.μ.E (A.read F) =
    ((∑ x, if F x then wordCount p v x else 0 : ℕ) : ℝ) / (released p q).card := by
  unfold read
  rw [Mix.swap (f := fun x i => if F x then A.f x i else 0),Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : F x
  · simp only [h,ite_true,A.matchWord]
  · simp only [h,ite_false,Mix.const,Nat.cast_zero,zero_div]

def root (c : Fin 5) (i : W) :=
  if usable p q v c then A.read (avoids v (fun _ => c)) i else 0

theorem root_eq (e : AtEdge v y p q) (c : Fin 5) :
    A.μ.E (A.root c) = cavity p q v c := by
  unfold root
  by_cases h : usable p q v c
  · simp only [h,ite_true]
    rw [read_eq,cavity,released_count e c h]
  · simp only [h,ite_false,Mix.const,excluded p q v c h]

def step (s : Schedule v) (c b : Fin 5) (j : ℕ) : StepData W where
  x := A.read (avoids v (s.ban c b j))
  y := A.read (avoids v (s.ban c b (j+1)))
  m := A.read (fun x => avoids v (s.ban c b j) x ∧ avoids v (s.ban c b (j+1)) x)

theorem step_eq (s : Schedule v) (c b : Fin 5) (j : ℕ) :
    (A.step s c b j).represents A.μ (released p q).card
      (s.state p c b j) (s.state p c b (j+1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold step read
    exact sum_nonneg fun x _ => ite_nonneg (A.pos x i) le_rfl
  · rw [switched_count]; exact A.read_eq _
  · rw [switched_count]; exact A.read_eq _
  · rw [overlap_count]; exact A.read_eq _


def price (ν : Mix O) (orders : O → Schedule v) (u : ℝ) (c b : Fin 5) (i : W) :=
  ν.E fun o => ∑ j ∈ range (orders o).n,
    (degree (L.erase v.val) ((orders o).site j) : ℝ) *
      (A.step (orders o) c b j).upper u i

end WordMix

def palette (p q : Pins L) (v : L) (y : exterior L) :=
  (other (p v y) (q v y)).filter (usable p q v)

/-- All tests after the word decomposition concern individual rows.
In particular the bounds on each switch are computed from words alone. -/
def WordCertificate (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ (w o : ℕ) (A : WordMix p q v (Fin w)) (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (C : Fin 5 → Fin w → ℝ) (s d : Fin w → ℝ) (m u t l n lo R u₀ : ℝ),
    0 < m ∧ 0 < n ∧ lo ≤ imbalance p q v y ∧ imbalance p q v y ≤ R ∧
    ∀ i,
      (∀ j ∈ palette p q v y, 0 ≤ C j i) ∧
      (∑ j : ↥(palette p q v y), (C j.val i - d i)) = 0 ∧
      (∀ r, r = lo ∨ r = R →
        Mix.score m u t l n R (A.root (p v y) i) (A.root (q v y) i) (C (q v y) i) (d i)
          (fun j : ↥(palette p q v y) => A.root j.val i - s i)
          (fun j : ↥(palette p q v y) => C j.val i - d i) r ≤ -1/125) ∧
      (∀ j, j ≠ p v y → usable p q v j → A.price ν orders u₀ j (p v y) i ≤ C j i)

theorem rows_of_words (e : AtEdge v y p q) (data : WordCertificate p q v y) :
    HasRows p q v y := by
  obtain ⟨w,o,A,ν,orders,C,s,d,m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,tests⟩ := data
  refine ⟨w,o,A.μ,ν,orders,palette p q v y,A.root,C,s,d,m,u,t,l,n,lo,R,
    filter_subset _ _,?_,A.root_eq e,?_,?_,hm,hn,hl,hr,fun i => (tests i).2.2.1,?_⟩
  · intro j hj no
    exact excluded p q v j (fun ok => no (mem_filter.mpr ⟨hj,ok⟩))
  · intro j hj
    rw [← A.μ.const 0]
    exact A.μ.mono fun i => (tests i).1 j hj
  · have h : A.μ.E (fun i => ∑ j : ↥(palette p q v y), (C j.val i - d i)) = 0 := by
      have eq (i) := (tests i).2.1
      simp only [eq,Mix.const]
    rw [Mix.swap (f := fun (j : ↥(palette p q v y)) i => C j.val i - d i)] at h
    simpa only [Mix.sub] using h
  · intro j hj pos
    refine ⟨u₀,fun k => A.step (orders k) j (p v y),fun k i _ => A.step_eq _ _ _ _,?_⟩
    exact fun i => (tests i).2.2.2 j hj (usable_of_delta j pos)

def WordBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card →
    p v y ≠ q v y → 0 < cavity p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) → WordCertificate p q v y

theorem rows_of_wordBound (words : WordBound) : RowBound :=
  fun v y p q e ord ne pos active => rows_of_words e (words v y p q e ord ne pos active)

theorem joint_of_words (words : WordBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_rows (rows_of_wordBound words)

end
end PC000657.Edge
#print axioms PC000657.Edge.WordMix.root_eq
#print axioms PC000657.Edge.WordMix.step_eq
#print axioms PC000657.Edge.joint_of_words

-- EdgeNormalize.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def rootTotal (p q : Pins L) (v : L) (f : Word v → ℝ) : ℝ :=
  ∑ c, if usable p q v c then
    ∑ x, if avoids v (fun _ => c) x then f x else 0
  else 0

theorem rootTotal_eq (e : AtEdge v y p q) :
    rootTotal p q v (fun x => (wordCount p v x : ℝ)) = (released p q).card := by
  have h : ∑ c, ((released p q).filter (fun σ => σ v = c)).card = (released p q).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  unfold rootTotal
  rw [← h,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  by_cases ok : usable p q v c
  · rw [ite_eq_left ok,released_count e c ok,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  · rw [ite_eq_right ok]
    have zero := excluded p q v c ok
    unfold cavity at zero
    exact ((div_eq_zero_iff.mp zero).resolve_right (release_pos p q).ne').symm

variable {W : Type} [Fintype W]

theorem rootTotal_linear (p q : Pins L) (v : L) (w : W → ℝ) (f : W → Word v → ℝ) :
    (∑ i, w i * rootTotal p q v (f i)) =
    rootTotal p q v (fun x => ∑ i, w i*f i x) := by
  unfold rootTotal
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  split
  · simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split <;> simp
  · simp

/-- Raw nonnegative combinations of child-word weights. -/
structure Raw (p q : Pins L) (v : L) (W : Type) [Fintype W] where
  w : W → ℝ
  f : W → Word v → ℝ
  coeff : ∀ i, 0 ≤ w i
  pos : ∀ i x, 0 ≤ f i x
  total : ∀ i, 0 < rootTotal p q v (f i)
  decomp : ∀ x, ∑ i, w i*f i x = (wordCount p v x : ℝ)

namespace Raw
variable (A : Raw p q v W)

theorem total_eq (e : AtEdge v y p q) :
    ∑ i, A.w i * rootTotal p q v (A.f i) = (released p q).card := by
  rw [rootTotal_linear]
  simpa only [A.decomp] using rootTotal_eq e

def toMix (e : AtEdge v y p q) : WordMix p q v W := by
  have ht : 0 < ∑ i, A.w i * rootTotal p q v (A.f i) := by
    rw [A.total_eq e]
    exact release_pos p q
  refine ⟨normalize A.w _ A.coeff A.total ht,
    fun x i => A.f i x / rootTotal p q v (A.f i),
    fun x i => div_nonneg (A.pos i x) (A.total i).le,?_⟩
  intro x
  rw [coordinate A.w _ A.coeff A.total ht (fun i => A.f i x),A.decomp,A.total_eq e]

end Raw
end
end PC000657.Edge
#print axioms PC000657.Edge.Raw.total_eq
#print axioms PC000657.Edge.Raw.toMix

-- EdgeFreeze.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def grand (v : L) := (L.erase v.val).filter fun g =>
  ∃ i ∈ children v, latticeDistance g i = 1

def farSites (v : L) := L.erase v.val \ (children v ∪ grand v)

abbrev grandSub (v : L) : grand v ⊆ L.erase v.val := filter_subset _ _
abbrev farSub (v : L) : farSites v ⊆ L.erase v.val := sdiff_subset

theorem child_level (i : ↥(children v)) : latticeDistance i.val v.val = 1 :=
  (mem_filter.mp i.property).2

theorem grand_level (g : ↥(grand v)) : latticeDistance g.val v.val = 2 := by
  obtain ⟨hg,i,hi,e⟩ := mem_filter.mp g.property
  have h := two_hops v.val i g.val (mem_filter.mp hi).2 e (mem_erase.mp hg).1
  unfold latticeDistance at *
  omega

theorem levels_differ {x y z : Vertex} (e : latticeDistance x y = 1) :
    latticeDistance x z ≠ latticeDistance y z := by
  have h := Strip.nearby e
  simp only [Strip.neighbors,mem_insert,mem_singleton,Prod.ext_iff] at h
  unfold latticeDistance
  omega

theorem grand_not_child (g : ↥(grand v)) : g.val ∉ children v := by
  intro h
  have a := grand_level g
  have b := child_level (v := v) ⟨_,h⟩
  change latticeDistance g.val v.val = 1 at b
  omega

theorem child_far (i : ↥(children v)) (z : ↥(farSites v)) :
    latticeDistance i.val z.val ≠ 1 := by
  intro e
  obtain ⟨hm,hn⟩ := mem_sdiff.mp z.property
  exact hn (mem_union_right _ (mem_filter.mpr ⟨hm,i.val,i.property,Strip.rev e⟩))

theorem classify (i : ↥(L.erase v.val)) :
    i.val ∈ children v ∨ i.val ∈ grand v ∨ i.val ∈ farSites v := by
  by_cases h : i.val ∈ children v ∪ grand v
  · exact (mem_union.mp h).imp id Or.inl
  exact .inr (.inr (mem_sdiff.mpr ⟨i.property,h⟩))

def pinOK (p : Pins L) (v : L) (i : ↥(L.erase v.val)) (a : Fin 5) :=
  ∀ z : exterior (L.erase v.val), latticeDistance i.val z.val = 1 →
    z.val ≠ v.val → a ≠ after p v 0 i z

def childOK (p : Pins L) (v : L) (x : Word v) :=
  ∀ i, pinOK p v ⟨_,childSub v i.property⟩ (x i)

def farOK (p : Pins L) (v : L) (r : Coloring (farSites v)) :=
  (∀ i, pinOK p v ⟨_,farSub v i.property⟩ (r i)) ∧
  (∀ i j, latticeDistance i.val j.val = 1 → r i ≠ r j)

def available (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) :=
  univ.filter fun a => pinOK p v ⟨_,grandSub v g.property⟩ a ∧
    ∀ j, latticeDistance g.val j.val = 1 → a ≠ r j

def compatible (v : L) (x : Word v) (g : ↥(grand v)) (a : Fin 5) : Prop :=
  ∀ i, latticeDistance g.val i.val = 1 → a ≠ x i

def choices (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v)) (g : ↥(grand v)) :=
  (available p v r g).filter (compatible v x g)

theorem base_iff (p : Pins L) (v : L) (σ : Coloring (L.erase v.val)) :
    σ ∈ base p v ↔ childOK p v (proj (childSub v) σ) ∧
      farOK p v (proj (farSub v) σ) ∧
      ∀ g, proj (grandSub v) σ g ∈ choices p v (proj (childSub v) σ) (proj (farSub v) σ) g := by
  simp only [base,mem_filter,mem_univ,true_and,choices,available]
  constructor
  · rintro ⟨hi,hp⟩
    refine ⟨fun i => hp _,⟨fun i => hp _,fun i j => hi ⟨_,farSub v i.property⟩ ⟨_,farSub v j.property⟩⟩,?_⟩
    intro g
    exact ⟨⟨hp _,fun j => hi ⟨_,grandSub v g.property⟩ ⟨_,farSub v j.property⟩⟩,
      fun i => hi ⟨_,grandSub v g.property⟩ ⟨_,childSub v i.property⟩⟩
  rintro ⟨hc,⟨hf,hr⟩,hg⟩
  have cross (i j : ↥(L.erase v.val)) (h : i.val ∈ grand v)
      (e : latticeDistance i.val j.val = 1) : σ i ≠ σ j := by
    let g : ↥(grand v) := ⟨_,h⟩
    rcases classify (v := v) j with c|a|f
    · exact (hg g).2 ⟨_,c⟩ e
    · exact False.elim (levels_differ e ((grand_level g).trans
        (grand_level (v := v) ⟨_,a⟩).symm))
    · exact (hg g).1.2 ⟨_,f⟩ e
  constructor
  · intro i j e
    rcases classify (v := v) i with c|a|f
    · have g : j.val ∈ grand v := mem_filter.mpr ⟨j.property,i.val,c,Strip.rev e⟩
      exact (cross j i g (Strip.rev e)).symm
    · exact cross i j a e
    rcases classify (v := v) j with d|b|r
    · exact False.elim (child_far (v := v) ⟨_,d⟩ ⟨_,f⟩ (Strip.rev e))
    · exact (cross j i b (Strip.rev e)).symm
    · exact hr ⟨_,f⟩ ⟨_,r⟩ e
  intro i
  rcases classify (v := v) i with c|a|f
  · exact hc ⟨_,c⟩
  · exact (hg ⟨_,a⟩).1.1
  · exact hf ⟨_,f⟩


def joinLayers (v : L) (x : Word v) (r : Coloring (farSites v)) (z : Coloring (grand v)) :
    Coloring (L.erase v.val) := fun i =>
  if h : i.val ∈ children v then x ⟨_,h⟩
  else if k : i.val ∈ grand v then z ⟨_,k⟩
  else r ⟨_,(classify (v := v) i).resolve_left h |>.resolve_left k⟩

theorem split_layers (v : L) (x : Word v) (r : Coloring (farSites v)) (z : Coloring (grand v)) :
    proj (childSub v) (joinLayers v x r z) = x ∧
    proj (farSub v) (joinLayers v x r z) = r ∧
    proj (grandSub v) (joinLayers v x r z) = z := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp [proj,restrict₂,joinLayers,i.property]
  · funext i
    have hn := (mem_sdiff.mp i.property).2
    have hc : i.val ∉ children v := fun h => hn (mem_union_left _ h)
    have hg : i.val ∉ grand v := fun h => hn (mem_union_right _ h)
    simp [proj,restrict₂,joinLayers,hc,hg]
  · funext i
    simp [proj,restrict₂,joinLayers,grand_not_child i,i.property]

def fixed (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v)) :=
  ((base p v).filter fun σ => proj (childSub v) σ = x).filter fun σ => proj (farSub v) σ = r

theorem fixed_iff (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v))
    (σ : Coloring (L.erase v.val)) :
    σ ∈ fixed p v x r ↔ proj (childSub v) σ = x ∧ proj (farSub v) σ = r ∧
      childOK p v x ∧ farOK p v r ∧ ∀ g, proj (grandSub v) σ g ∈ choices p v x r g := by
  rw [fixed,mem_filter,mem_filter,base_iff]
  constructor
  · rintro ⟨⟨h,rfl⟩,rfl⟩
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨⟨h,rfl⟩,rfl⟩

theorem fixed_card (p : Pins L) (v : L) (x : Word v) (r : Coloring (farSites v))
    (hc : childOK p v x) (hr : farOK p v r) :
    (fixed p v x r).card = ∏ g, (choices p v x r g).card := by
  rw [← Fintype.card_piFinset]
  apply card_bij (fun σ _ => proj (grandSub v) σ)
  · intro σ h
    exact Fintype.mem_piFinset.mpr ((fixed_iff p v x r σ).mp h).2.2.2.2
  · intro σ h τ k eq
    obtain ⟨a,b,_⟩ := (fixed_iff p v x r σ).mp h
    obtain ⟨d,e,_⟩ := (fixed_iff p v x r τ).mp k
    funext i
    rcases classify (v := v) i with c|g|f
    · exact congrFun (a.trans d.symm) ⟨_,c⟩
    · exact congrFun eq ⟨_,g⟩
    · exact congrFun (b.trans e.symm) ⟨_,f⟩
  · intro z hz
    obtain ⟨a,b,d⟩ := split_layers v x r z
    refine ⟨joinLayers v x r z,(fixed_iff ..).mpr ⟨a,b,hc,hr,?_⟩,d⟩
    rw [d]
    exact Fintype.mem_piFinset.mp hz

def frozen (p : Pins L) (v : L) :=
  univ.filter (fun r : Coloring (farSites v) => farOK p v r)

/-- Exact count for every child word. All words use the same frozen exteriors. -/
theorem freeze (p : Pins L) (v : L) (x : Word v) :
    wordCount p v x = ∑ r ∈ frozen p v,
      if childOK p v x then ∏ g, (choices p v x r g).card else 0 := by
  have eq : ∑ r, (fixed p v x r).card = wordCount p v x := by
    unfold fixed wordCount
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← eq,frozen,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : childOK p v x ∧ farOK p v r
  · rw [ite_eq_left h.2,ite_eq_left h.1,fixed_card p v x r h.1 h.2]
  have empty : fixed p v x r = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨σ,hs⟩
    obtain ⟨_,_,hc,hr,_⟩ := (fixed_iff ..).mp hs
    exact h ⟨hc,hr⟩
  rw [empty,card_empty]
  split <;> first | rfl | split <;> first | rfl | exact False.elim (h ⟨by assumption,by assumption⟩)

end
end PC000657.Edge
#print axioms PC000657.Edge.freeze

-- EdgeArity.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def parents (v : L) (g : ↥(grand v)) := neighbors g.val ∩ children v

def arity (v : L) (g : ↥(grand v)) := (parents v g).card

theorem neighbor_step {x z : Vertex} (h : z ∈ neighbors x) : latticeDistance x z = 1 := by
  simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at h
  unfold latticeDistance
  omega

theorem arity_pos (g : ↥(grand v)) : 0 < arity v g := by
  obtain ⟨_,i,hi,e⟩ := mem_filter.mp g.property
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨nearby e,hi⟩⟩

/-- A length-two path to g can first move horizontally toward g or
vertically toward g. An unused coordinate just gives a redundant candidate. -/
def candidates (v g : Vertex) : Finset Vertex :=
  { (if v.1 < g.1 then v.1+1 else v.1-1, v.2),
    (v.1, if v.2 < g.2 then v.2+1 else v.2-1) }

theorem arity_le (g : ↥(grand v)) : arity v g ≤ 2 := by
  have sub : parents v g ⊆ candidates v.val g.val := by
    intro i h
    obtain ⟨ng,hc⟩ := mem_inter.mp h
    have eg := neighbor_step ng
    have ev := (mem_filter.mp hc).2
    have dist := grand_level g
    simp only [candidates,mem_insert,mem_singleton,Prod.ext_iff]
    unfold latticeDistance at eg ev dist
    split_ifs <;> omega
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_singleton _).le))

theorem neighbor_bound (x : Vertex) : (neighbors x).card ≤ 4 := by
  unfold neighbors
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))

/-- Each fixed constraint occupies one of the directions outside the parents. -/
theorem available_card (p : Pins L) (v : L) (r : Coloring (farSites v)) (g : ↥(grand v)) :
    arity v g < (available p v r g).card := by
  let D := neighbors g.val \ parents v g
  let ban : Vertex → Fin 5 := fun x => if h : x ∈ farSites v then r ⟨x,h⟩ else
    if k : x ∈ exterior (L.erase v.val) then after p v 0 ⟨_,grandSub v g.property⟩ ⟨x,k⟩ else 0
  have sub : univ \ D.image ban ⊆ available p v r g := by
    intro a ha
    have no := (mem_sdiff.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro z e _ eq
      have hn : z.val ∉ farSites v := fun h => z.property.1 (farSub v h)
      have nc : z.val ∉ parents v g :=
        fun h => z.property.1 (childSub v (mem_inter.mp h).2)
      apply no
      refine mem_image.mpr ⟨z.val,mem_sdiff.mpr ⟨nearby e,nc⟩,?_⟩
      simpa [ban,hn,z.property] using eq.symm
    · intro j e eq
      have nc : j.val ∉ parents v g :=
        fun h => (mem_sdiff.mp j.property).2 (mem_union_left _ (mem_inter.mp h).2)
      apply no
      refine mem_image.mpr ⟨j.val,mem_sdiff.mpr ⟨nearby e,nc⟩,?_⟩
      simpa [ban,j.property] using eq.symm
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have h := card_image_le (s := D) (f := ban)
  unfold D at h ⊢
  rw [card_sdiff_of_subset (show parents v g ⊆ neighbors g.val from inter_subset_left)] at h
  have := neighbor_bound g.val
  have small := arity_le g
  unfold arity at *
  omega

theorem compatible_pos (x : Word v) (g : ↥(grand v)) (A : Finset (Fin 5))
    (ha : arity v g < A.card) : 0 < (A.filter (compatible v x g)).card := by
  let ban : Vertex → Fin 5 := fun i => if h : i ∈ children v then x ⟨_,h⟩ else 0
  have no : ¬ A ⊆ (parents v g).image ban := fun h =>
    (Nat.not_le_of_lt ha) ((card_le_card h).trans card_image_le)
  obtain ⟨c,hc,h⟩ := not_subset.mp no
  apply card_pos.mpr
  refine ⟨c,mem_filter.mpr ⟨hc,?_⟩⟩
  intro i e eq
  apply h
  refine mem_image.mpr ⟨i.val,mem_inter.mpr ⟨nearby e,i.property⟩,?_⟩
  simpa [ban,i.property] using eq.symm

end
end PC000657.Edge
#print axioms PC000657.Edge.arity_le
#print axioms PC000657.Edge.available_card

-- EdgeFactors.lean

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

-- EdgeLocal.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

/-- Minimal lists can be chosen independently of any exterior realization. -/
abbrev Minimal (v : L) :=
  ∀ g : ↥(grand v), {A : Finset (Fin 5) // A.card = arity v g + 1}

def minimalOf (a : FrozenRow p v) : Minimal v :=
  fun g => ⟨(a.2 g).val,(mem_powersetCard.mp (a.2 g).property).2⟩

def localWeight (p : Pins L) (v : L) (A : Minimal v) (x : Word v) : ℝ :=
  if childOK p v x then ∏ g, factor v x g (A g).val else 0

def localRead (p q : Pins L) (v : L) (A : Minimal v) (F : Word v → Prop)
    [DecidablePred F] :=
  ∑ x, if F x then localWeight p v A x / rootTotal p q v (localWeight p v A) else 0

def localRoot (p q : Pins L) (v : L) (A : Minimal v) (c : Fin 5) :=
  if usable p q v c then localRead p q v A (avoids v (fun _ => c)) else 0

def localUpper (p q : Pins L) (v : L) (A : Minimal v) (s : Schedule v)
    (c b : Fin 5) (j : ℕ) (u : ℝ) :=
  let F := avoids v (s.ban c b j)
  let G := avoids v (s.ban c b (j+1))
  1 - 2*u*Real.sqrt (localRead p q v A (fun x => F x ∧ G x)) +
    u^2 * max (localRead p q v A F) (localRead p q v A G)

def localPrice {o : ℕ} (p q : Pins L) (v : L) (A : Minimal v)
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (u : ℝ) (c b : Fin 5) :=
  ν.E fun k => ∑ j ∈ range (orders k).n,
    (degree (L.erase v.val) ((orders k).site j) : ℝ) *
      localUpper p q v A (orders k) c b j u

def rowAt (_e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v))) : Minimal v :=
  minimalOf (p := p) (v := v) (rowIndex p v i)

theorem project_root (e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v))) (c : Fin 5) :
    (actualMix e).root c i = localRoot p q v (rowAt e i) c := by
  rfl

theorem project_price {o : ℕ} (e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v)))
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (u : ℝ) (c b : Fin 5) :
    (actualMix e).price ν orders u c b i =
      localPrice p q v (rowAt e i) ν orders u c b := by
  rfl

def RowTests (p q : Pins L) (v : L) (y : exterior L) {o : ℕ}
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (m u t l n lo R u₀ : ℝ) : Prop :=
    ∀ A : Minimal v, ∃ (C : Fin 5 → ℝ) (s d : ℝ),
      (∀ j ∈ palette p q v y, 0 ≤ C j) ∧
      (∑ j : ↥(palette p q v y), (C j.val - d)) = 0 ∧
      (∀ z, z = lo ∨ z = R →
        Mix.score m u t l n R (localRoot p q v A (p v y)) (localRoot p q v A (q v y))
          (C (q v y)) d (fun j : ↥(palette p q v y) => localRoot p q v A j.val - s)
          (fun j : ↥(palette p q v y) => C j.val - d) z ≤ -1/125) ∧
      (∀ j, j ≠ p v y → usable p q v j →
        localPrice p q v A ν orders u₀ j (p v y) ≤ C j)

/-- The parameters and orders are chosen before quantifying over the lists.
There are no count coordinates of the original domain in this test. -/
def LocalTest (p q : Pins L) (v : L) (y : exterior L) (r : ℝ) : Prop :=
  ∃ (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (m u t l n lo R u₀ : ℝ),
    0 < m ∧ 0 < n ∧ lo ≤ r ∧ r ≤ R ∧
    RowTests p q v y ν orders m u t l n lo R u₀

theorem words_of_local (e : AtEdge v y p q) (h : LocalTest p q v y (imbalance p q v y)) :
    WordCertificate p q v y := by
  obtain ⟨o,ν,orders,m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,tests⟩ := h
  choose C s d ht using tests
  refine ⟨_,o,actualMix e,ν,orders,fun c i => C (rowAt e i) c,
    fun i => s (rowAt e i),fun i => d (rowAt e i),m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,?_⟩
  intro i
  simp only [project_root,project_price]
  exact ht (rowAt e i)

def LocalBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → p v y ≠ q v y → usable p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → LocalTest p q v y r

theorem wordBound_of_local (h : LocalBound) : WordBound := by
  intro L v y p q e ord ne pos active
  have ok : usable p q v (p v y) := by
    by_contra no
    exact pos.ne' (excluded p q v _ no)
  have hb := cavity_lt e.flip
  rw [cavity_symm q p] at hb
  have den := sub_pos.mpr hb
  apply words_of_local e
  apply h v y p q e ne ok active
  · exact div_nonneg (sub_nonneg.mpr (cavity_order e ord)) den.le
  exact (div_le_one den).mpr (sub_le_sub_right (cavity_lt e).le _)

theorem joint_of_local (h : LocalBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_words (wordBound_of_local h)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_local

-- EdgeSlots.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem four (x : Vertex) : (neighbors x).card = 4 := by
  unfold neighbors
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp [Prod.ext_iff]
  all_goals omega

theorem child_set (v : L) : children v = neighbors v.val ∩ L := by
  ext x
  simp only [children,mem_filter,mem_erase,mem_inter]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    exact ⟨nearby (rev e),h⟩
  rintro ⟨h,hx⟩
  have e := rev (neighbor_step h)
  refine ⟨⟨?_,hx⟩,e⟩
  intro eq
  subst x
  simp [latticeDistance] at e

def slots (v : L) (z : Vertex) := (neighbors v.val \ L).erase z

theorem slot_count (v : L) (z : exterior L) (e : latticeDistance v.val z.val = 1) :
    (slots v z.val).card + (children v).card = 3 := by
  have h : z.val ∈ neighbors v.val \ L := mem_sdiff.mpr ⟨nearby e,z.property.1⟩
  have ht := card_sdiff_add_card_inter (neighbors v.val) L
  rw [four] at ht
  have pos := card_pos.mpr ⟨_,h⟩
  rw [slots,card_erase_of_mem h,child_set]
  omega

def atSlot (p : Pins L) (v : L) (z : Vertex) :=
  if h : z ∈ exterior L then p v ⟨_,h⟩ else 0

def banned (p : Pins L) (v : L) (z : Vertex) := (slots v z).image (atSlot p v)

theorem freeSlot (p : Pins L) (v : L) (z : Vertex) (a : Fin 5) :
    a ∉ banned p v z ↔ ∀ j : exterior L, latticeDistance v.val j.val = 1 →
      j.val ≠ z → a ≠ p v j := by
  constructor
  · intro h j adj ne eq
    apply h
    refine mem_image.mpr ⟨j.val,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨nearby adj,j.property.1⟩⟩,?_⟩
    simpa [atSlot,j.property] using eq.symm
  intro h he
  obtain ⟨x,hx,eq⟩ := mem_image.mp he
  obtain ⟨ne,hn⟩ := mem_erase.mp hx
  obtain ⟨adj,out⟩ := mem_sdiff.mp hn
  have hy : x ∈ exterior L := ⟨out,v.val,v.property,neighbor_step adj⟩
  apply h ⟨x,hy⟩ (neighbor_step adj) ne
  simpa [atSlot,hy] using eq.symm

theorem usable_iff (e : AtEdge v y p q) (ne : p v y ≠ q v y) (a : Fin 5) :
    usable p q v a ↔ a ∉ banned p v y.val := by
  rw [freeSlot]
  have eq (j : exterior L) (h : latticeDistance v.val j.val = 1) (hn : j.val ≠ y.val) :
      p v j = q v j := by
    by_contra no
    exact hn (congrArg Subtype.val (e.2 v j h no).2)
  constructor
  · rintro (hp|hq) j h hn
    · exact hp j h
    rw [eq j h hn]
    exact hq j h
  intro free
  by_cases ha : a = p v y
  · right
    intro j h
    by_cases hj : j.val = y.val
    · rw [show j = y from Subtype.ext hj,ha]
      exact ne
    rw [← eq j h hj]
    exact free j h hj
  left
  intro j h
  by_cases hj : j.val = y.val
  · rw [show j = y from Subtype.ext hj]
    exact ha
  exact free j h hj

theorem child_slots (i : ↥(children v)) :
    (slots (L := L.erase v.val) ⟨_,childSub v i.property⟩ v.val).card +
      degree (L.erase v.val) i.val = 3 :=
  slot_count ⟨_,childSub v i.property⟩
    ⟨v.val,notMem_erase _ _,i.val,childSub v i.property,child_level i⟩ (child_level i)

theorem childOK_iff (p : Pins L) (v : L) (x : Word v) :
    childOK p v x ↔ ∀ i : ↥(children v), x i ∉
      banned (after p v 0) ⟨_,childSub v i.property⟩ v.val := by
  simp only [freeSlot]
  rfl


theorem root_cases (e : AtEdge v y p q) (active : (children v).Nonempty) :
    let k := (children v).card
    let m := (banned p v y.val).card
    (k = 3 ∧ m = 0) ∨ (k = 2 ∧ m = 1) ∨ (k = 1 ∧ (m = 1 ∨ m = 2)) := by
  have hk := card_pos.mpr active
  have eq := slot_count v y e.1
  have le : (banned p v y.val).card ≤ (slots v y.val).card := card_image_le
  by_cases h : (slots v y.val).Nonempty
  · have hb : 0 < (banned p v y.val).card := card_pos.mpr (h.image _)
    dsimp
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at le eq
  dsimp
  omega

theorem incident (g : ↥(grand v)) (i : ↥(children v)) :
    i.val ∈ parents v g ↔ latticeDistance g.val i.val = 1 := by
  rw [parents,mem_inter]
  exact ⟨fun h => neighbor_step h.1,fun h => ⟨nearby h,i.property⟩⟩

theorem degree_eq (i : ↥(children v)) :
    degree (L.erase v.val) i.val =
      ((grand v).filter fun g => i.val ∈ neighbors g).card := by
  unfold degree
  congr 1
  ext g
  rw [mem_filter,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    exact ⟨mem_filter.mpr ⟨h,i.val,i.property,e⟩,nearby e⟩
  rintro ⟨h,adj⟩
  have he := neighbor_step adj
  have ne : g ≠ i.val := by
    intro eq
    subst g
    simp [latticeDistance] at he
  exact ⟨⟨ne,grandSub v h⟩,he⟩

theorem factor_eq (v : L) (x : Word v) (g : ↥(grand v)) (A : Finset (Fin 5)) :
    factor v x g A = ((A \ ((univ.filter fun i : ↥(children v) =>
      i.val ∈ parents v g).image x)).card : ℝ) := by
  unfold factor
  congr 2
  ext a
  simp only [mem_filter,mem_sdiff,mem_image,mem_univ,true_and,incident,compatible]
  exact and_congr_right fun _ => ⟨fun h ⟨i,e,eq⟩ => h i e eq.symm,
    fun h i e eq => h ⟨i,e,eq.symm⟩⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.usable_iff
#print axioms PC000657.Edge.child_slots
#print axioms PC000657.Edge.root_cases
#print axioms PC000657.Edge.degree_eq
#print axioms PC000657.Edge.factor_eq

-- EdgeDiagonal.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def corner (a i j : Vertex) : Vertex := (i.1+j.1-a.1,i.2+j.2-a.2)

theorem corner_symm (a i j : Vertex) : corner a i j = corner a j i := by
  simp [corner,add_comm]

theorem corner_adj {a i j : Vertex} (h : latticeDistance j a = 1) :
    latticeDistance (corner a i j) i = 1 := by
  simp only [corner,latticeDistance] at *
  omega

set_option maxHeartbeats 800000 in
theorem common_corner {a i j g : Vertex}
    (u : latticeDistance i a = 1) (w : latticeDistance j a = 1)
    (s : latticeDistance g i = 1) (t : latticeDistance g j = 1)
    (ne : i ≠ j) (ng : g ≠ a) : g = corner a i j := by
  simp only [Ne,Prod.ext_iff,corner] at ne ng ⊢
  replace u := nearby (rev u)
  replace w := nearby (rev w)
  replace s := nearby (rev s)
  replace t := nearby (rev t)
  simp only [neighbors,mem_insert,mem_singleton,Prod.ext_iff] at u w s t
  omega

def shared (v : L) (i j : Vertex) :=
  (grand v).filter fun g => latticeDistance g i = 1 ∧ latticeDistance g j = 1

theorem shared_eq (i j : ↥(children v)) (ne : i ≠ j) :
    shared v i.val j.val = {corner v.val i.val j.val} ∩ L.erase v.val := by
  ext g
  simp only [shared,mem_filter,mem_inter,mem_singleton]
  constructor
  · rintro ⟨hg,s,t⟩
    have h := grandSub v hg
    exact ⟨common_corner (child_level i) (child_level j) s t
      (fun eq => ne (Subtype.ext eq)) (mem_erase.mp h).1,h⟩
  rintro ⟨rfl,h⟩
  have hi := corner_adj (i := i.val) (child_level j)
  refine ⟨mem_filter.mpr ⟨h,i.val,i.property,hi⟩,hi,?_⟩
  rw [corner_symm]
  exact corner_adj (child_level i)

theorem shared_le (i j : ↥(children v)) (ne : i ≠ j) :
    (shared v i.val j.val).card ≤ 1 := by
  rw [shared_eq i j ne]
  exact (card_le_card inter_subset_left).trans (card_singleton _).le

def reach (v : L) (i : Vertex) := (neighbors i).erase v.val

theorem window (i : ↥(children v)) (S : Finset Vertex) (sub : S ⊆ reach v i.val) :
    (S ∩ L).card ≤ degree (L.erase v.val) i.val ∧
    degree (L.erase v.val) i.val + S.card ≤ 3 + (S ∩ L).card := by
  have eq : degree (L.erase v.val) i.val = (reach v i.val ∩ L).card := by
    rw [degree_eq]
    congr 1
    ext g
    simp only [mem_filter,reach,mem_inter,mem_erase]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨⟨(mem_erase.mp (grandSub v h)).1,nearby (rev (neighbor_step e))⟩,
        (mem_erase.mp (grandSub v h)).2⟩
    rintro ⟨⟨ne,h⟩,hg⟩
    have e := rev (neighbor_step h)
    exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hg⟩,i.val,i.property,e⟩,nearby e⟩
  have le := card_le_card (show S \ L ⊆ reach v i.val \ L from
    fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have h₁ := card_sdiff_add_card_inter S L
  have h₂ := card_sdiff_add_card_inter (reach v i.val) L
  have size : (reach v i.val).card = 3 := by
    rw [reach,card_erase_of_mem (nearby (child_level i)),four]
  rw [eq]
  exact ⟨card_le_card (inter_subset_inter sub (Subset.refl _)),by omega⟩

def flag (v : L) (i j : Vertex) := (shared v i j).card

theorem flag_symm (v : L) (i j : Vertex) : flag v i j = flag v j i := by
  simp only [flag,shared,and_comm]

theorem flag_degree (i j : ↥(children v)) :
    flag v i.val j.val ≤ degree (L.erase v.val) i.val := by
  rw [degree_eq]
  apply card_le_card
  intro g h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,nearby (mem_filter.mp h).2.1⟩

theorem flag_single (i j : ↥(children v)) (ne : i ≠ j)
    (h : corner v.val i.val j.val ≠ v.val) :
    flag v i.val j.val = ({corner v.val i.val j.val} ∩ L : Finset Vertex).card := by
  rw [flag,shared_eq i j ne]
  congr 1
  ext g
  simp only [mem_inter,mem_singleton,mem_erase]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,e.1.symm ▸ h,e.2⟩⟩

theorem wing_range (i j : ↥(children v)) (ne : i ≠ j)
    (h : corner v.val i.val j.val ≠ v.val) :
    degree (L.erase v.val) i.val ≤ 2 + flag v i.val j.val := by
  have sub : {corner v.val i.val j.val} ⊆ reach v i.val :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨h,nearby (rev (corner_adj (child_level j)))⟩)
  have le := (window i _ sub).2
  rw [card_singleton] at le
  rw [flag_single i j ne h]
  omega

end
end PC000657.Edge
#print axioms PC000657.Edge.shared_eq
#print axioms PC000657.Edge.wing_range

-- EdgeTriple.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem corner_inj {a i j k : Vertex} (eq : corner a i j = corner a i k) : j = k := by
  simp only [corner,Prod.ext_iff] at *
  omega

theorem middle_range (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : corner v.val i.val j.val ≠ v.val) (h' : corner v.val i.val k.val ≠ v.val) :
    let s := flag v i.val j.val + flag v i.val k.val
    s ≤ degree (L.erase v.val) i.val ∧ degree (L.erase v.val) i.val ≤ 1 + s := by
  let a := corner v.val i.val j.val
  let b := corner v.val i.val k.val
  have ab : a ≠ b := fun e => jk (Subtype.ext (corner_inj e))
  have sub : {a,b} ⊆ reach v i.val := by
    apply insert_subset
    · exact mem_erase.mpr ⟨h,nearby (rev (corner_adj (child_level j)))⟩
    exact singleton_subset_iff.mpr (mem_erase.mpr ⟨h',nearby (rev (corner_adj (child_level k)))⟩)
  have w := window i _ sub
  have eq : ({a,b} ∩ L : Finset Vertex).card =
      ({a} ∩ L : Finset Vertex).card + ({b} ∩ L : Finset Vertex).card := by
    rw [show ({a,b} ∩ L : Finset Vertex) = ({a} ∩ L) ∪ ({b} ∩ L) by
      ext; simp only [mem_inter,mem_union,mem_insert,mem_singleton]; tauto,card_union_of_disjoint]
    exact disjoint_left.mpr fun z ha hb => ab
      ((mem_singleton.mp (mem_inter.mp ha).1).symm.trans (mem_singleton.mp (mem_inter.mp hb).1))
  rw [eq,card_insert_of_notMem (by simpa using ab),card_singleton] at w
  dsimp only
  rw [flag_single i j ij h,flag_single i k ik h']
  unfold a b at w
  omega

theorem same_axis (i j : ↥(children v)) (ij : i ≠ j)
    (axis : i.val.1 = v.val.1 ↔ j.val.1 = v.val.1) : corner v.val i.val j.val = v.val := by
  have a := nearby (rev (child_level i))
  have b := nearby (rev (child_level j))
  have x : i.val ≠ j.val := fun e => ij (Subtype.ext e)
  simp only [neighbors,mem_insert,mem_singleton,Ne,Prod.ext_iff,corner] at a b x ⊢
  omega

theorem opposite_pair (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    corner v.val i.val k.val = v.val ∨ corner v.val i.val j.val = v.val ∨
    corner v.val j.val k.val = v.val := by
  by_cases e : i.val.1 = v.val.1 ↔ k.val.1 = v.val.1
  · exact Or.inl (same_axis i k ik e)
  by_cases f : i.val.1 = v.val.1 ↔ j.val.1 = v.val.1
  · exact Or.inr (Or.inl (same_axis i j ij f))
  exact Or.inr (Or.inr (same_axis j k jk (by tauto)))

end
end PC000657.Edge
#print axioms PC000657.Edge.middle_range
#print axioms PC000657.Edge.opposite_pair

-- EdgeShapes.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

abbrev branch (v : L) (i : ↥(children v)) := degree (L.erase v.val) i.val
abbrev link (v : L) (i j : ↥(children v)) := flag v i.val j.val

def TripleRange (e f d h l : ℕ) : Prop :=
  e ≤ 1 ∧ f ≤ e ∧ e ≤ d ∧ d ≤ 2+e ∧ e+f ≤ h ∧ h ≤ 1+e+f ∧
  f ≤ l ∧ l ≤ 2+f ∧ (e = f → d ≤ l)

def TripleShape (v : L) : Prop :=
  ∃ i j k : ↥(children v), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (children v).attach = {i,j,k} ∧ shared v i.val k.val = ∅ ∧
    TripleRange (link v i j) (link v j k) (branch v i) (branch v j) (branch v k)

theorem ordered_shape (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (all : (children v).attach = {i,j,k})
    (opp : corner v.val i.val k.val = v.val)
    (ord : link v j k ≤ link v i j) (tie : link v i j = link v j k → branch v i ≤ branch v k) :
    TripleShape v := by
  have a : corner v.val i.val j.val ≠ v.val :=
    fun h => jk (Subtype.ext (corner_inj (h.trans opp.symm)))
  have b : corner v.val k.val j.val ≠ v.val := by
    rw [corner_symm] at opp
    exact fun h => ij (Subtype.ext (corner_inj (opp.trans h.symm)))
  have empty : shared v i.val k.val = ∅ := by
    rw [shared_eq i k ik,opp]
    ext
    simp
  have m := middle_range j i k ij.symm jk ik (by rw [corner_symm]; exact a)
    (by rw [corner_symm]; exact b)
  rw [flag_symm v j.val i.val] at m
  refine ⟨i,j,k,ij,ik,jk,all,empty,shared_le i j ij,ord,flag_degree i j,
    wing_range i j ij a,m.1,?_,?_,?_,tie⟩
  · rw [add_assoc]
    exact m.2
  · rw [link,flag_symm]
    exact flag_degree k j
  · rw [link,flag_symm]
    exact wing_range k j jk.symm b

theorem orient_shape (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (all : (children v).attach = {i,j,k})
    (opp : corner v.val i.val k.val = v.val) : TripleShape v := by
  by_cases h : link v j k ≤ link v i j ∧ (link v i j = link v j k → branch v i ≤ branch v k)
  · exact ordered_shape i j k ij ik jk all opp h.1 h.2
  apply ordered_shape k j i jk.symm ik.symm ij.symm
  · rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto
  · rw [corner_symm]; exact opp
  · unfold link at *
    rw [flag_symm v j.val i.val,flag_symm v k.val j.val]
    omega
  unfold link at *
  rw [flag_symm v j.val i.val,flag_symm v k.val j.val]
  omega

theorem triple_shape (h : (children v).card = 3) : TripleShape v := by
  obtain ⟨i,j,k,ij,ik,jk,all⟩ := card_eq_three.mp (card_attach.trans h)
  rcases opposite_pair i j k ij ik jk with o|o|o
  · exact orient_shape i j k ij ik jk all o
  · apply orient_shape i k j ik ij jk.symm _ o
    rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto
  apply orient_shape j i k ij.symm jk ik _ o
  rw [all]; ext; simp only [mem_insert,mem_singleton]; tauto

theorem branch_le (i : ↥(children v)) : branch v i ≤ 3 := by
  have h := child_slots i
  unfold branch
  omega

def PairShape (v : L) : Prop :=
  ∃ i j : ↥(children v), i ≠ j ∧ (children v).attach = {i,j} ∧
    link v i j ≤ 1 ∧ link v i j ≤ branch v i ∧ branch v i ≤ branch v j ∧ branch v j ≤ 3

theorem pair_shape (h : (children v).card = 2) : PairShape v := by
  obtain ⟨i,j,ij,all⟩ := card_eq_two.mp (card_attach.trans h)
  rcases le_total (branch v i) (branch v j) with le|le
  · exact ⟨i,j,ij,all,shared_le i j ij,flag_degree i j,le,branch_le j⟩
  exact ⟨j,i,ij.symm,all.trans (pair_comm _ _),shared_le j i ij.symm,flag_degree j i,le,branch_le i⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.triple_shape
#print axioms PC000657.Edge.pair_shape

-- EdgeKeys.lean

namespace PC000657.Edge
open Finset
open scoped Classical

structure CaseKey where
  k : ℕ
  mask : ℕ
  e : ℕ
  f : ℕ
  d : ℕ
  h : ℕ
  l : ℕ
  deriving DecidableEq, Repr

def triples : List CaseKey := do
  let e ← [1,0]
  let f ← (List.range (e+1)).reverse
  let d ← List.range' e 3
  let h ← List.range' (e+f) 2
  let l ← List.range' f 3
  if (e = f → d ≤ l) ∧ 0 < d+h+l then
    return ⟨3,0,e,f,d,h,l⟩
  else []

def pairs : List CaseKey := do
  let m ← [16,2]
  let e ← [1,0]
  let d ← List.range' e (4-e)
  let h ← List.range' d (4-d)
  if 0 < d+h then return ⟨2,m,e,0,d,h,0⟩ else []

def singles : List CaseKey := do
  let m ← [16,2,24,18]
  let d ← List.range' 1 3
  return ⟨1,m,0,0,d,0,0⟩

def caseKeys := triples ++ pairs ++ singles

theorem key_count : caseKeys.length = 83 := by decide

set_option maxHeartbeats 1500000 in
theorem distinct_keys : caseKeys.Nodup := by decide +kernel

theorem in_range {x a n : ℕ} (lo : a ≤ x) (hi : x < a+n) :
    x ∈ List.range' a n := by
  exact List.mem_range'.mpr ⟨x-a,by omega,by omega⟩

theorem triple_key {e f d h l : ℕ} (r : TripleRange e f d h l)
    (active : 0 < d+h+l) : CaseKey.mk 3 0 e f d h l ∈ caseKeys := by
  obtain ⟨a,b,c,w,t,u,g,z,tie⟩ := r
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  simp only [triples,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨e,?_,f,?_,d,in_range c (by omega),h,in_range t (by omega),l,in_range g (by omega),?_⟩
  · simp; omega
  · simp; omega
  rw [ite_eq_left ⟨tie,active⟩]
  exact List.mem_singleton.mpr rfl

theorem pair_key {m e d h : ℕ} (hm : m ∈ [16,2]) (he : e ≤ 1) (ed : e ≤ d)
    (dh : d ≤ h) (hh : h ≤ 3) (active : 0 < d+h) :
    CaseKey.mk 2 m e 0 d h 0 ∈ caseKeys := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  simp only [pairs,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨m,hm,e,?_,d,in_range ed (by omega),h,in_range dh (by omega),?_⟩
  · simp; omega
  rw [ite_eq_left active]
  exact List.mem_singleton.mpr rfl

theorem single_key {m d : ℕ} (hm : m ∈ [16,2,24,18]) (hd : 0 < d) (le : d ≤ 3) :
    CaseKey.mk 1 m 0 0 d 0 0 ∈ caseKeys := by
  apply List.mem_append.mpr
  right
  simp only [singles,List.bind_eq_flatMap,List.mem_flatMap]
  exact ⟨m,hm,d,in_range hd (by omega),List.mem_singleton.mpr rfl⟩

end PC000657.Edge
#print axioms PC000657.Edge.key_count
#print axioms PC000657.Edge.distinct_keys

-- EdgeMasks.lean

namespace PC000657.Edge
open Finset
open scoped Classical

theorem swap_preserves (T : Finset (Fin 5)) (a b x : Fin 5) (h : a ∈ T ↔ b ∈ T) :
    Equiv.swap a b x ∈ T ↔ x ∈ T := by
  by_cases ha : x = a
  · rw [ha,Equiv.swap_apply_left]; exact h.symm
  by_cases hb : x = b
  · rw [hb,Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem rename_mask {S T : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b)
    (ha : a ∉ S) (zero : 0 ∉ T) (hb : b ∈ S ↔ 1 ∈ T) (size : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ ∀ x, σ x ∈ T ↔ x ∈ S := by
  obtain ⟨π,eq⟩ := Equiv.Perm.exists_map_finset_eq S T size
  have mem (x : Fin 5) : π x ∈ T ↔ x ∈ S := by
    rw [← eq]
    exact mem_map' π.toEmbedding
  let τ := π.trans (Equiv.swap (π a) 0)
  have fix : τ a = 0 := Equiv.swap_apply_left _ _
  have keep (x : Fin 5) : τ x ∈ T ↔ x ∈ S :=
    (swap_preserves T (π a) 0 (π x) ((mem a).trans (iff_of_false ha zero))).trans (mem x)
  refine ⟨τ.trans (Equiv.swap (τ b) 1),?_,Equiv.swap_apply_left _ _,fun x =>
    (swap_preserves T (τ b) 1 (τ x) ((keep b).trans hb)).trans (keep x)⟩
  change Equiv.swap (τ b) 1 (τ a) = 0
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => ne (τ.injective e)) (by rw [fix]; decide),fix]

def missing (m : ℕ) := univ.filter fun x : Fin 5 => m.testBit x.val

def Labels (S : Finset (Fin 5)) (a b : Fin 5) (m : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ ∀ x, σ x ∈ missing m ↔ x ∈ S

theorem masks_one {S : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b) (ha : a ∉ S)
    (size : S.card = 1) : ∃ m ∈ [16,2], Labels S a b m := by
  by_cases h : b ∈ S
  · exact ⟨2,by decide,rename_mask ne ha (by decide) (iff_of_true h (by decide))
      (size.trans (by decide))⟩
  exact ⟨16,by decide,rename_mask ne ha (by decide) (iff_of_false h (by decide))
    (size.trans (by decide))⟩

theorem masks_two {S : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b) (ha : a ∉ S)
    (size : S.card = 2) : ∃ m ∈ [24,18], Labels S a b m := by
  by_cases h : b ∈ S
  · exact ⟨18,by decide,rename_mask ne ha (by decide) (iff_of_true h (by decide))
      (size.trans (by decide))⟩
  exact ⟨24,by decide,rename_mask ne ha (by decide) (iff_of_false h (by decide))
    (size.trans (by decide))⟩

end PC000657.Edge
#print axioms PC000657.Edge.rename_mask

-- EdgeCoverage.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

/-- A labeling of all actual children by the occupied positions of a key. -/
inductive Layout (v : L) : CaseKey → Prop
| single (m : ℕ) (i : ↥(children v)) (cover : (children v).attach = {i}) :
    Layout v ⟨1,m,0,0,branch v i,0,0⟩
| pair (m : ℕ) (i j : ↥(children v)) (ij : i ≠ j) (cover : (children v).attach = {i,j}) :
    Layout v ⟨2,m,link v i j,0,branch v i,branch v j,0⟩
| triple (i j k : ↥(children v)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cover : (children v).attach = {i,j,k}) (opp : shared v i.val k.val = ∅) :
    Layout v ⟨3,0,link v i j,link v j k,branch v i,branch v j,branch v k⟩

def Fits (v : L) (y : exterior L) (p q : Pins L) (c : CaseKey) : Prop :=
  Layout v c ∧ Labels (banned p v y.val) (p v y) (q v y) c.mask

theorem case_coverage (edge : AtEdge v y p q) (ne : p v y ≠ q v y)
    (ok : usable p q v (p v y)) (active : ∃ x ∈ children v, 0 < degree (L.erase v.val) x) :
    ∃ c ∈ caseKeys, Fits v y p q c := by
  have ha := (usable_iff edge ne _).mp ok
  obtain ⟨x,hx,positive⟩ := active
  let z : ↥(children v) := ⟨x,hx⟩
  change 0 < branch v z at positive
  have hz : z ∈ (children v).attach := mem_attach _ _
  rcases root_cases edge ⟨x,hx⟩ with ⟨n,size⟩|⟨n,size⟩|⟨n,size⟩
  · obtain ⟨i,j,k,ij,ik,jk,all,opp,r⟩ := triple_shape n
    have total : 0 < branch v i + branch v j + branch v k := by
      rw [all,mem_insert,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h <;> rw [h] at positive <;> omega
    have no : q v y ∉ banned p v y.val := by rw [card_eq_zero.mp size]; simp
    refine ⟨_,triple_key r total,.triple i j k ij ik jk all opp,?_⟩
    exact rename_mask (T := missing 0) ne ha (by decide) (iff_of_false no (by decide)) (size.trans (by decide))
  · obtain ⟨i,j,ij,all,a,b,c,d⟩ := pair_shape n
    obtain ⟨m,hm,lab⟩ := masks_one ne ha size
    have total : 0 < branch v i + branch v j := by
      rw [all,mem_insert,mem_singleton] at hz
      rcases hz with h|h <;> rw [h] at positive <;> omega
    exact ⟨_,pair_key hm a b c d total,.pair m i j ij all,lab⟩
  have labels : ∃ m ∈ [16,2,24,18], Labels (banned p v y.val) (p v y) (q v y) m := by
    rcases size with s|s
    · obtain ⟨m,hm,lab⟩ := masks_one ne ha s
      exact ⟨m,by simp at hm ⊢; tauto,lab⟩
    obtain ⟨m,hm,lab⟩ := masks_two ne ha s
    exact ⟨m,by simp at hm ⊢; tauto,lab⟩
  obtain ⟨m,hm,lab⟩ := labels
  obtain ⟨i,all⟩ := card_eq_one.mp (card_attach.trans n)
  rw [all,mem_singleton] at hz
  rw [← hz] at all
  exact ⟨_,single_key hm positive (branch_le z),.single m z all,lab⟩

def CaseBound (c : CaseKey) : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → Fits v y p q c →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → LocalTest p q v y r

theorem joint_of_cases (tests : ∀ c ∈ caseKeys, CaseBound c) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_local
  intro L v y p q edge ne ok active
  obtain ⟨c,hc,fit⟩ := case_coverage edge ne ok active
  exact tests c hc v y p q edge fit

end
end PC000657.Edge
#print axioms PC000657.Edge.case_coverage
#print axioms PC000657.Edge.joint_of_cases

-- EdgePanels.lean

namespace PC000657.Edge

structure Panel where
  lo : ℕ
  hi : ℕ
  M : ℕ
  V : ℤ
  T : ℤ
  B : ℤ
  N : ℕ

structure Entry where
  key : CaseKey
  U : ℕ
  panels : List Panel

def chain (a : ℕ) : List Panel → Bool
  | [] => a == 1000
  | b :: bs => decide (a = b.lo ∧ b.lo < b.hi ∧ b.hi ≤ 1000 ∧ 0 < b.M ∧ 0 < b.N)
    && chain b.hi bs

def validEntry (e : Entry) : Bool := decide (e.U ≤ 200) && chain 0 e.panels

theorem chain_cover {a : ℕ} {bs : List Panel} (h : chain a bs = true)
    (ne : a < 1000) {r : ℝ} (lo : a / (1000 : ℝ) ≤ r) (hi : r ≤ 1) :
    ∃ b ∈ bs, 0 < b.M ∧ 0 < b.N ∧ b.lo / (1000 : ℝ) ≤ r ∧ r ≤ b.hi / (1000 : ℝ) := by
  induction bs generalizing a with
  | nil =>
    simp [chain] at h
    omega
  | cons b bs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,_,upper,m,n⟩,rest⟩ := h
    by_cases le : r ≤ b.hi / (1000 : ℝ)
    · exact ⟨b,List.mem_cons_self,m,n,lo,le⟩
    have small : b.hi < 1000 := by
      by_contra! bad
      rw [le_antisymm upper bad] at le
      norm_num at le
      exact le.not_ge hi
    obtain ⟨c,hc,p⟩ := ih rest small (le_of_not_ge le)
    exact ⟨c,List.mem_cons_of_mem _ hc,p⟩

end PC000657.Edge
#print axioms PC000657.Edge.chain_cover

-- EdgeBook.lean

namespace PC000657.Edge
-- Generated by generate_book.py from edge_certificate.txt.
def book : List Entry := [
  ⟨⟨3,0,1,1,1,2,1⟩,170,[
    ⟨0,250,1667,1311,-448,965,5326⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,1,1,2,2⟩,170,[
    ⟨0,250,8067,553,3661,824,3791⟩,
    ⟨250,500,10219,-131,251,1530,7532⟩,
    ⟨500,1000,11788,-8416,16053,30000,9914⟩]⟩,
  ⟨⟨3,0,1,1,1,2,3⟩,170,[
    ⟨0,125,10474,359,3765,615,13810⟩,
    ⟨125,250,12528,-41,5027,736,26564⟩,
    ⟨250,375,10000,1000,0,2000,10000⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,21876,-12383,60000,30000,53063⟩]⟩,
  ⟨⟨3,0,1,1,1,3,1⟩,170,[
    ⟨0,250,6637,642,1540,949,7225⟩,
    ⟨250,500,35915,-2076,20475,-28,5316⟩,
    ⟨500,1000,15068,-26651,60000,30000,6291⟩]⟩,
  ⟨⟨3,0,1,1,1,3,2⟩,170,[
    ⟨0,125,5187,1473,2176,1103,6579⟩,
    ⟨125,250,12210,301,3270,1249,6672⟩,
    ⟨250,375,26761,-950,21083,-25,6557⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,16994,-15679,47444,30000,9853⟩]⟩,
  ⟨⟨3,0,1,1,1,3,3⟩,170,[
    ⟨0,62,5272,2219,2813,1213,8467⟩,
    ⟨62,125,13938,167,5990,644,7401⟩,
    ⟨125,187,35675,-3914,15006,-870,10633⟩,
    ⟨187,250,31897,-2761,13217,-182,11057⟩,
    ⟨250,375,21297,74,21538,810,15376⟩,
    ⟨375,500,26424,-6152,60000,30000,57570⟩,
    ⟨500,1000,18854,-20021,60000,30000,9815⟩]⟩,
  ⟨⟨3,0,1,1,2,2,2⟩,170,[
    ⟨0,125,45696,-6702,19315,-2473,7702⟩,
    ⟨125,250,20330,-1537,9518,-111,8904⟩,
    ⟨250,375,10000,1000,0,2000,10000⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,12595,-9003,18602,30000,9975⟩]⟩,
  ⟨⟨3,0,1,1,2,2,3⟩,170,[
    ⟨0,62,72327,-11400,35663,-5450,10003⟩,
    ⟨62,125,20462,-645,9399,191,11877⟩,
    ⟨125,187,19945,-375,8975,519,11353⟩,
    ⟨187,250,19385,-388,8517,702,10613⟩,
    ⟨250,375,18035,-383,6643,1158,11394⟩,
    ⟨375,500,21261,-4317,60000,30000,9971⟩,
    ⟨500,1000,13882,-11405,27280,30000,9975⟩]⟩,
  ⟨⟨3,0,1,1,2,3,2⟩,170,[
    ⟨0,62,60080,-8615,27293,-3680,9960⟩,
    ⟨62,125,51161,-6008,24577,-2476,9801⟩,
    ⟨125,187,20359,-513,9107,461,7895⟩,
    ⟨187,250,22772,-835,9862,525,11290⟩,
    ⟨250,375,21566,-603,8175,1078,13015⟩,
    ⟨375,500,21239,-4643,60000,30000,9943⟩,
    ⟨500,1000,14796,-15002,38866,30000,9903⟩]⟩,
  ⟨⟨3,0,1,1,2,3,3⟩,170,[
    ⟨0,62,61804,-8841,30122,-4091,9831⟩,
    ⟨62,93,21513,-314,10259,245,11382⟩,
    ⟨93,125,19398,-34,9104,508,16146⟩,
    ⟨125,156,15125,580,6876,933,11508⟩,
    ⟨156,187,31873,-2099,13976,-110,13088⟩,
    ⟨187,218,25195,-879,10858,541,14052⟩,
    ⟨218,250,22666,-368,9461,891,14854⟩,
    ⟨250,312,31921,-583,31062,986,10372⟩,
    ⟨312,375,28226,-2505,60000,30000,9962⟩,
    ⟨375,500,21690,-5731,60000,30000,9954⟩,
    ⟨500,1000,16376,-18942,50543,30000,9904⟩]⟩,
  ⟨⟨3,0,1,1,3,2,3⟩,170,[
    ⟨0,62,15029,563,7122,532,10215⟩,
    ⟨62,93,32751,-2716,15934,-978,9567⟩,
    ⟨93,125,12877,1093,5872,1049,10307⟩,
    ⟨125,156,12111,1287,5421,1252,10655⟩,
    ⟨156,187,54708,-5109,25470,-1658,11685⟩,
    ⟨187,218,42316,-2940,18851,-434,11691⟩,
    ⟨218,250,23701,-408,10181,835,11920⟩,
    ⟨250,312,23401,-214,9688,1431,12194⟩,
    ⟨312,375,31064,-3591,60000,30000,12123⟩,
    ⟨375,500,21686,-6384,60000,30000,12123⟩,
    ⟨500,1000,16029,-16525,44016,30000,9965⟩]⟩,
  ⟨⟨3,0,1,1,3,3,3⟩,170,[
    ⟨0,31,75171,-10766,36474,-5056,10002⟩,
    ⟨31,46,75075,-10226,36198,-4674,10011⟩,
    ⟨46,62,62219,-7489,30079,-3306,10028⟩,
    ⟨62,69,62482,-7192,30375,-3158,10035⟩,
    ⟨69,77,62597,-7086,30455,-3079,10041⟩,
    ⟨77,85,62771,-6961,30580,-2993,10047⟩,
    ⟨85,93,62998,-6842,30733,-2910,10055⟩,
    ⟨93,97,63165,-6687,30900,-2829,10061⟩,
    ⟨97,101,63275,-6623,30977,-2785,10066⟩,
    ⟨101,105,63377,-6556,31050,-2740,10070⟩,
    ⟨105,109,47706,-3919,23268,-1415,10306⟩,
    ⟨109,113,44087,-3276,21470,-1080,10371⟩,
    ⟨113,117,40139,-2592,19500,-723,10445⟩,
    ⟨117,121,35106,-1750,16978,-285,10543⟩,
    ⟨121,125,27922,-588,13367,314,10684⟩,
    ⟨125,128,27894,-551,13336,348,10667⟩,
    ⟨128,132,27869,-531,13301,376,10684⟩,
    ⟨132,136,27824,-495,13282,409,13454⟩,
    ⟨136,140,27781,-460,13252,443,10786⟩,
    ⟨140,144,27742,-424,13221,478,10815⟩,
    ⟨144,148,27701,-388,13189,514,10848⟩,
    ⟨148,152,27661,-351,13158,549,10883⟩,
    ⟨152,156,27622,-315,13127,585,10920⟩,
    ⟨156,159,27582,-273,13106,618,10953⟩,
    ⟨159,163,27553,-249,13073,647,10991⟩,
    ⟨163,171,27521,-229,13005,693,11059⟩,
    ⟨171,179,27444,-152,12944,765,11164⟩,
    ⟨179,187,27374,-74,12877,839,13460⟩,
    ⟨187,194,27308,-56,12828,877,13430⟩,
    ⟨194,202,27284,-76,12779,900,13467⟩,
    ⟨202,218,27171,-92,12547,969,12052⟩,
    ⟨218,234,27438,-173,12676,983,14616⟩,
    ⟨234,250,52464,-2125,50658,21371,14869⟩,
    ⟨250,500,29595,-670,60000,30000,5986⟩,
    ⟨500,1000,17336,-23440,60000,30000,9773⟩]⟩,
  ⟨⟨3,0,1,0,1,1,0⟩,170,[
    ⟨0,500,2518,325,420,566,3657⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,1,1,1⟩,170,[
    ⟨0,500,3915,38,695,513,5518⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,1,1,2⟩,170,[
    ⟨0,250,16581,-1885,4779,-25,5659⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,1,2,0⟩,170,[
    ⟨0,500,8656,-343,3035,814,4306⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,1,2,1⟩,170,[
    ⟨0,250,18159,-2228,5193,-37,2871⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,1,2,2⟩,170,[
    ⟨0,250,12638,-361,4790,586,6979⟩,
    ⟨250,500,12991,-381,4290,1052,8213⟩,
    ⟨500,1000,11078,-7601,10825,30000,9953⟩]⟩,
  ⟨⟨3,0,1,0,2,1,0⟩,170,[
    ⟨0,500,2937,889,691,1077,861⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,2,1,1⟩,170,[
    ⟨0,250,15186,-1813,4851,-76,6524⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,2,1,2⟩,170,[
    ⟨0,250,26544,-3326,11670,-865,5156⟩,
    ⟨250,500,15134,-508,5698,1000,6452⟩,
    ⟨500,1000,11078,-7601,10825,30000,9953⟩]⟩,
  ⟨⟨3,0,1,0,2,2,0⟩,170,[
    ⟨0,250,18668,-2955,7717,-783,8255⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,1,0,2,2,1⟩,170,[
    ⟨0,250,14712,-1161,5481,257,3195⟩,
    ⟨250,500,13751,-287,4427,1112,2686⟩,
    ⟨500,1000,11154,-7431,11002,30000,9893⟩]⟩,
  ⟨⟨3,0,1,0,2,2,2⟩,170,[
    ⟨0,125,45111,-6584,21326,-2722,9293⟩,
    ⟨125,250,20412,-911,9223,359,9323⟩,
    ⟨250,375,19650,-1165,8662,521,9920⟩,
    ⟨375,500,17381,-3194,60000,30000,9628⟩,
    ⟨500,1000,11893,-7992,13578,30000,9991⟩]⟩,
  ⟨⟨3,0,1,0,3,1,0⟩,170,[
    ⟨0,250,16052,-2390,10130,-1159,4790⟩,
    ⟨250,500,22122,-564,16761,585,5217⟩,
    ⟨500,1000,18580,-21128,60000,30000,9817⟩]⟩,
  ⟨⟨3,0,1,0,3,1,1⟩,170,[
    ⟨0,250,7702,435,3287,687,3990⟩,
    ⟨250,500,5524,743,-659,2104,4586⟩,
    ⟨500,1000,19187,-22008,60000,30000,9692⟩]⟩,
  ⟨⟨3,0,1,0,3,1,2⟩,170,[
    ⟨0,125,3305,1990,567,1468,8787⟩,
    ⟨125,250,14794,-93,6586,681,9239⟩,
    ⟨250,375,10058,397,4718,1130,11797⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,12927,-10208,22643,30000,9858⟩]⟩,
  ⟨⟨3,0,1,0,3,2,0⟩,170,[
    ⟨0,125,3496,1953,1729,1163,34019⟩,
    ⟨125,250,5076,1322,1700,1279,14877⟩,
    ⟨250,500,8298,438,307,2093,21354⟩,
    ⟨500,1000,17568,-16820,54188,30000,9055⟩]⟩,
  ⟨⟨3,0,1,0,3,2,1⟩,170,[
    ⟨0,125,29446,-3753,10460,-720,7807⟩,
    ⟨125,250,7190,997,2902,1170,7986⟩,
    ⟨250,375,16129,-622,15698,133,14600⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,13597,-11425,28163,30000,9591⟩]⟩,
  ⟨⟨3,0,1,0,3,2,2⟩,170,[
    ⟨0,62,19576,-355,9294,105,9760⟩,
    ⟨62,125,34573,-3337,15882,-1031,12320⟩,
    ⟨125,187,19206,-476,8681,479,11339⟩,
    ⟨187,250,21796,-1068,9643,396,8570⟩,
    ⟨250,312,18830,-732,8142,698,3737⟩,
    ⟨312,375,24537,-1113,60000,30000,12062⟩,
    ⟨375,500,20228,-5142,60000,30000,14805⟩,
    ⟨500,1000,13669,-10876,25008,30000,9978⟩]⟩,
  ⟨⟨3,0,0,0,0,0,1⟩,170,[
    ⟨0,1000,1508,-63,-58,499,1714⟩]⟩,
  ⟨⟨3,0,0,0,0,0,2⟩,170,[
    ⟨0,500,7150,-642,2129,213,3236⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,0,1,0⟩,170,[
    ⟨0,1000,582,136,-81,566,4685⟩]⟩,
  ⟨⟨3,0,0,0,0,1,1⟩,170,[
    ⟨0,500,2715,110,504,527,4038⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,0,1,2⟩,170,[
    ⟨0,250,25349,-3629,6859,-554,2687⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,1,0,1⟩,170,[
    ⟨0,500,3427,-169,878,499,1582⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,1,0,2⟩,170,[
    ⟨0,250,19567,-3108,4409,-240,3569⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,1,1,1⟩,170,[
    ⟨0,500,4430,344,883,1187,1802⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,1,1,2⟩,170,[
    ⟨0,250,21150,-2991,6442,-372,7774⟩,
    ⟨250,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨3,0,0,0,2,0,2⟩,170,[
    ⟨0,250,7147,545,2502,906,14746⟩,
    ⟨250,500,12565,-159,4306,1241,7514⟩,
    ⟨500,1000,17398,-23167,60000,30000,16414⟩]⟩,
  ⟨⟨3,0,0,0,2,1,2⟩,170,[
    ⟨0,125,41114,-6167,15090,-1830,2001⟩,
    ⟨125,250,5673,936,2197,1047,17200⟩,
    ⟨250,375,10000,1000,0,2000,10000⟩,
    ⟨375,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10911,-7833,9608,30000,9857⟩]⟩,
  ⟨⟨2,16,1,0,1,1,0⟩,154,[
    ⟨0,500,3048,-66,339,521,2632⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,16,1,0,1,2,0⟩,154,[
    ⟨0,500,5616,-121,1578,679,1825⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,16,1,0,1,3,0⟩,154,[
    ⟨0,250,12268,-1310,5312,-267,3447⟩,
    ⟨250,500,11986,-924,1965,1364,9998⟩,
    ⟨500,1000,17719,-23229,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,1,0,2,2,0⟩,154,[
    ⟨0,250,12932,-998,4675,328,2070⟩,
    ⟨250,500,15610,-1199,6327,426,8827⟩,
    ⟨500,1000,17684,-24635,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,1,0,2,3,0⟩,154,[
    ⟨0,125,6649,706,2901,655,4190⟩,
    ⟨125,250,15840,-1291,6238,163,8327⟩,
    ⟨250,375,18745,-1799,7297,144,9236⟩,
    ⟨375,500,15012,-13788,60000,30000,10000⟩,
    ⟨500,1000,18016,-25261,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,1,0,3,3,0⟩,154,[
    ⟨0,62,11307,207,5338,273,12023⟩,
    ⟨62,125,29253,-4232,11725,-1186,10235⟩,
    ⟨125,156,29777,-4035,12069,-1082,10704⟩,
    ⟨156,187,30461,-4049,12252,-1018,11216⟩,
    ⟨187,218,31012,-4013,12442,-950,10598⟩,
    ⟨218,250,20642,-1855,8345,-50,10780⟩,
    ⟨250,500,14152,-1232,60000,30000,11142⟩,
    ⟨500,1000,18007,-28386,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,0,1,0⟩,154,[
    ⟨0,1000,1515,190,-87,523,5929⟩]⟩,
  ⟨⟨2,16,0,0,0,2,0⟩,154,[
    ⟨0,500,2860,678,972,709,433⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,16,0,0,0,3,0⟩,154,[
    ⟨0,250,9574,-624,3074,422,6993⟩,
    ⟨250,500,14999,-1610,10500,-517,5629⟩,
    ⟨500,1000,19606,-18505,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,1,1,0⟩,154,[
    ⟨0,500,2356,-14,368,531,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,16,0,0,1,2,0⟩,154,[
    ⟨0,250,16903,-2942,5133,-429,32575⟩,
    ⟨250,500,12229,-842,4856,406,9804⟩,
    ⟨500,1000,17055,-20285,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,1,3,0⟩,154,[
    ⟨0,250,9065,-541,2852,327,9403⟩,
    ⟨250,500,6369,88,1808,1103,1854⟩,
    ⟨500,1000,17632,-23183,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,2,2,0⟩,154,[
    ⟨0,250,7087,199,2459,728,7605⟩,
    ⟨250,500,16095,-1347,5817,459,9217⟩,
    ⟨500,1000,17662,-23156,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,2,3,0⟩,154,[
    ⟨0,125,23119,-3192,9792,-956,5559⟩,
    ⟨125,250,11501,-376,4661,488,9303⟩,
    ⟨250,375,13142,-792,5180,500,7116⟩,
    ⟨375,500,14418,-11656,60000,30000,10000⟩,
    ⟨500,1000,18198,-26023,60000,30000,10000⟩]⟩,
  ⟨⟨2,16,0,0,3,3,0⟩,154,[
    ⟨0,62,16078,-971,7241,-174,10000⟩,
    ⟨62,93,11626,-68,5564,239,10000⟩,
    ⟨93,125,9802,196,4853,401,10000⟩,
    ⟨125,156,9689,111,4721,439,10000⟩,
    ⟨156,171,9909,34,4787,440,10000⟩,
    ⟨171,187,9826,8,4703,465,10000⟩,
    ⟨187,202,9784,-18,4642,485,10000⟩,
    ⟨202,210,9875,-46,4667,488,10000⟩,
    ⟨210,218,9843,-57,4631,499,10000⟩,
    ⟨218,226,9811,-67,4595,511,10000⟩,
    ⟨226,234,9780,-76,4560,522,10000⟩,
    ⟨234,242,10678,-274,4871,463,10000⟩,
    ⟨242,250,33000,-4065,46962,-4085,9995⟩,
    ⟨250,375,10496,-177,60000,30000,10000⟩,
    ⟨375,500,14179,-11337,60000,30000,10000⟩,
    ⟨500,1000,18577,-28713,60000,30000,10000⟩]⟩,
  ⟨⟨2,2,1,0,1,1,0⟩,154,[
    ⟨0,500,10506,24,-677,495,2246⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,2,1,0,1,2,0⟩,154,[
    ⟨0,500,10891,-322,-886,514,2945⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,2,1,0,1,3,0⟩,154,[
    ⟨0,250,11483,9,-846,546,3108⟩,
    ⟨250,500,13966,-745,-2358,1014,4599⟩,
    ⟨500,1000,15311,-2056,-736,30000,3597⟩]⟩,
  ⟨⟨2,2,1,0,2,2,0⟩,154,[
    ⟨0,250,11360,44,-884,565,3499⟩,
    ⟨250,500,14029,-779,-3173,1360,5673⟩,
    ⟨500,1000,14487,-2297,-1193,30000,3468⟩]⟩,
  ⟨⟨2,2,1,0,2,3,0⟩,154,[
    ⟨0,250,11664,-124,-889,552,5564⟩,
    ⟨250,375,13677,-441,-1223,555,7899⟩,
    ⟨375,500,10990,-681,-3123,1203,9048⟩,
    ⟨500,1000,15222,-2763,-1338,30000,4048⟩]⟩,
  ⟨⟨2,2,1,0,3,3,0⟩,154,[
    ⟨0,250,12369,-348,-1057,606,10724⟩,
    ⟨250,375,14393,-839,-2727,1169,8750⟩,
    ⟨375,500,10189,-922,-1,30000,10724⟩,
    ⟨500,1000,16119,-3258,-1520,30000,4751⟩]⟩,
  ⟨⟨2,2,0,0,0,1,0⟩,154,[
    ⟨0,1000,10442,-30,-595,446,4346⟩]⟩,
  ⟨⟨2,2,0,0,0,2,0⟩,154,[
    ⟨0,500,10512,17,-735,496,5928⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,2,0,0,0,3,0⟩,154,[
    ⟨0,500,12281,-555,-54,121,1380⟩,
    ⟨500,1000,14690,-1653,-634,30000,419⟩]⟩,
  ⟨⟨2,2,0,0,1,1,0⟩,154,[
    ⟨0,500,10578,-54,-746,499,1982⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨2,2,0,0,1,2,0⟩,154,[
    ⟨0,500,11479,-379,-824,469,3220⟩,
    ⟨500,1000,14568,-1644,-644,30000,2010⟩]⟩,
  ⟨⟨2,2,0,0,1,3,0⟩,154,[
    ⟨0,250,11266,-13,-810,518,2929⟩,
    ⟨250,500,14126,-914,-1488,642,1865⟩,
    ⟨500,1000,15672,-2139,-733,30000,1854⟩]⟩,
  ⟨⟨2,2,0,0,2,2,0⟩,154,[
    ⟨0,250,11551,-27,-926,574,3079⟩,
    ⟨250,500,14061,-864,-2975,1275,5448⟩,
    ⟨500,1000,14612,-2403,-1247,30000,3073⟩]⟩,
  ⟨⟨2,2,0,0,2,3,0⟩,154,[
    ⟨0,250,11919,-199,-959,572,3689⟩,
    ⟨250,375,14010,-524,-1359,597,3689⟩,
    ⟨375,500,11508,-776,-2980,1146,3694⟩,
    ⟨500,1000,15383,-2874,-1394,30000,3612⟩]⟩,
  ⟨⟨2,2,0,0,3,3,0⟩,154,[
    ⟨0,250,12357,-370,-975,561,4711⟩,
    ⟨250,375,14408,-907,-2542,1089,4706⟩,
    ⟨375,437,11240,-825,-2746,1056,4238⟩,
    ⟨437,500,11699,-979,-90,30000,10000⟩,
    ⟨500,1000,16321,-3343,-1534,30000,4238⟩]⟩,
  ⟨⟨1,16,0,0,1,0,0⟩,140,[
    ⟨0,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,16,0,0,2,0,0⟩,140,[
    ⟨0,500,10000,1000,0,2000,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,16,0,0,3,0,0⟩,140,[
    ⟨0,500,49102,-10804,19934,-3058,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,2,0,0,1,0,0⟩,140,[
    ⟨0,1000,10522,72,-749,561,2891⟩]⟩,
  ⟨⟨1,2,0,0,2,0,0⟩,140,[
    ⟨0,500,10696,63,-983,681,3690⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,2,0,0,3,0,0⟩,140,[
    ⟨0,500,13094,-463,-252,274,5337⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,24,0,0,1,0,0⟩,140,[
    ⟨0,1000,6649,-1820,-816,956,10000⟩]⟩,
  ⟨⟨1,24,0,0,2,0,0⟩,140,[
    ⟨0,500,4561,-393,421,421,10000⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,24,0,0,3,0,0⟩,140,[
    ⟨0,250,9903,-990,3961,0,10000⟩,
    ⟨250,500,26114,-8028,60000,30000,10000⟩,
    ⟨500,1000,21069,-18998,60000,30000,10000⟩]⟩,
  ⟨⟨1,18,0,0,1,0,0⟩,140,[
    ⟨0,1000,10682,-220,-390,390,10000⟩]⟩,
  ⟨⟨1,18,0,0,2,0,0⟩,140,[
    ⟨0,500,10657,-96,-525,437,2281⟩,
    ⟨500,1000,10000,1000,0,2000,10000⟩]⟩,
  ⟨⟨1,18,0,0,3,0,0⟩,140,[
    ⟨0,500,11036,-424,-417,327,10000⟩,
    ⟨500,1000,12888,-1359,-197,30000,10000⟩]⟩]

set_option maxHeartbeats 2000000 in
theorem book_keys : book.map Entry.key = caseKeys := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem book_valid : book.all validEntry = true := by decide +kernel

end PC000657.Edge
#print axioms PC000657.Edge.book_keys
#print axioms PC000657.Edge.book_valid

-- EdgeWitness.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section

/-- The outstanding inequalities use the exact integer parameters in the witness.
The schedule distribution must work for all minimal lists simultaneously. -/
def WitnessRows (e : Entry) (b : Panel) : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → Fits v y p q e.key →
    ∃ (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v),
      RowTests p q v y ν orders (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000)
        (b.N/1000) (b.lo/1000) (b.hi/1000) (e.U/100)

theorem joint_of_book (tests : ∀ e ∈ book, ∀ b ∈ e.panels, WitnessRows e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_cases
  intro c hc
  rw [← book_keys] at hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have ok := List.all_eq_true.mp book_valid e he
  have chain_ok := (Bool.and_eq_true _ _ |>.mp ok).2
  intro L v y p q edge fit r lo hi
  obtain ⟨b,hb,hm,hn,lower,upper⟩ := chain_cover chain_ok (by decide)
    (r := r) (by simpa using lo) hi
  obtain ⟨o,ν,orders,rows⟩ := tests e he b hb v y p q edge fit
  refine ⟨o,ν,orders,b.M/1000,b.V/1000,b.T/1000,b.B/1000,b.N/1000,
    b.lo/1000,b.hi/1000,e.U/100,?_,?_,lower,upper,rows⟩
  · exact div_pos (by exact_mod_cast hm) (by norm_num)
  · exact div_pos (by exact_mod_cast hn) (by norm_num)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_book

-- EdgeStar.lean

namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

abbrev Kid (v : L) := ↥(children v)
abbrev Site (v : L) := ↥(grand v)

def touches (i : Kid v) (g : Site v) := i.val ∈ parents v g
def hits (i : Kid v) := univ.filter (touches i)
def common (i j : Kid v) := hits i ∩ hits j
def own (i : Kid v) := univ.filter fun g : Site v => parents v g = {i.val}

theorem hit_iff (i : Kid v) (g : Site v) : g ∈ hits i ↔ i.val ∈ parents v g := by
  simp [hits,touches]

theorem hits_size (i : Kid v) : (hits i).card = branch v i := by
  rw [branch,degree_eq]
  apply card_bij (fun g _ => g.val)
  · exact fun g hg => mem_filter.mpr ⟨g.property,(mem_inter.mp ((hit_iff i g).mp hg)).1⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact ⟨⟨x,hx⟩,(hit_iff _ _).mpr (mem_inter.mpr ⟨h,i.property⟩),rfl⟩

theorem common_size (i j : Kid v) : (common i j).card = link v i j := by
  apply card_bij (fun g _ => g.val)
  · intro g hg
    simp only [common,mem_inter,hit_iff,incident] at hg
    exact mem_filter.mpr ⟨g.property,hg⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  simp only [common,mem_inter,hit_iff,incident]
  exact h

/-- The noncentral children have disjoint sets of incident sites. -/
def Star (j : Kid v) : Prop :=
  ∀ i k : Kid v, i ≠ j → k ≠ j → i ≠ k → Disjoint (hits i) (hits k)

theorem star_single (j : Kid v) (cover : (children v).attach = {j}) : Star j := by
  intro i k ne
  exact (ne (mem_singleton.mp (cover ▸ mem_attach (children v) i))).elim

theorem star_pair (i j : Kid v) (cover : (children v).attach = {i,j}) : Star j := by
  have only (z : Kid v) (h : z ≠ j) : z = i := by
    have a := mem_attach (children v) z
    rw [cover,mem_insert,mem_singleton] at a
    exact a.resolve_right h
  intro a b ha hb ne
  exact (ne ((only a ha).trans (only b hb).symm)).elim

theorem star_triple (i j k : Kid v) (cover : (children v).attach = {i,j,k})
    (opp : shared v i.val k.val = ∅) : Star j := by
  have dis : Disjoint (hits i) (hits k) := by
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    exact (common_size i k).trans (by rw [link,flag,opp,card_empty])
  have only (z : Kid v) (h : z ≠ j) : z = i ∨ z = k := by
    have a := mem_attach (children v) z
    rw [cover,mem_insert,mem_insert,mem_singleton] at a
    exact a.imp_right (fun b => b.resolve_left h)
  intro a b ha hb ne
  rcases only a ha with rfl|rfl <;> rcases only b hb with rfl|rfl
  · exact (ne rfl).elim
  · exact dis
  · exact dis.symm
  · exact (ne rfl).elim

def wings (j : Kid v) := (univ : Finset (Kid v)).erase j

theorem wing_mem (i j : Kid v) : i ∈ wings j ↔ i ≠ j := by simp [wings]

theorem own_iff (i : Kid v) (g : Site v) :
    g ∈ own i ↔ g ∈ hits i ∧ ∀ k : Kid v, g ∈ hits k → k = i := by
  simp only [own,mem_filter,mem_univ,true_and,hit_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨mem_singleton_self _,fun _ e => Subtype.ext (mem_singleton.mp e)⟩
  rintro ⟨hi,only⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr hi)
  intro z hz
  exact mem_singleton.mpr (congrArg Subtype.val (only ⟨z,(mem_inter.mp hz).2⟩ hz))

theorem split_wing {j : Kid v} (star : Star j) (i : Kid v) (ne : i ≠ j) :
    hits i \ hits j = own i := by
  ext g
  rw [mem_sdiff,own_iff]
  refine and_congr_right fun hi => ⟨?_,fun h hj => ne (h j hj).symm⟩
  intro no k hk
  by_contra ki
  have kj : k ≠ j := fun e => no (e ▸ hk)
  exact disjoint_left.mp (star k i kj ne ki) hk hi

theorem wing_count {j : Kid v} (star : Star j) (i : Kid v) (ne : i ≠ j) :
    (own i).card + link v i j = branch v i := by
  rw [← split_wing star i ne,← common_size,← hits_size,common]
  exact card_sdiff_add_card_inter _ _

theorem no_wing (j : Kid v) (g : Site v) :
    g ∈ own j ↔ g ∉ (wings j).biUnion hits := by
  rw [own_iff,mem_biUnion]
  constructor
  · exact fun h ⟨i,hi,hg⟩ => ((wing_mem i j).mp hi) (h.2 i hg)
  intro h
  have only (i : Kid v) (hg : g ∈ hits i) : i = j := by
    by_contra ne
    exact h ⟨i,(wing_mem i j).mpr ne,hg⟩
  obtain ⟨z,hz⟩ := card_pos.mp (arity_pos g)
  let i : Kid v := ⟨z,(mem_inter.mp hz).2⟩
  have mem : g ∈ hits i := (hit_iff _ _).mpr hz
  exact ⟨only i mem ▸ mem,only⟩

theorem hub_count {j : Kid v} (star : Star j) :
    (own j).card + (∑ i ∈ wings j, link v i j) = branch v j := by
  let f := fun i : Kid v => common i j
  have eq : (wings j).biUnion f = hits j \ own j := by
    ext g
    simp only [mem_biUnion,f,common,mem_inter,mem_sdiff,no_wing,not_not]
    constructor
    · exact fun ⟨i,h,u,w⟩ => ⟨w,i,h,u⟩
    · exact fun ⟨w,i,h,u⟩ => ⟨i,h,u,w⟩
  have sub : own j ⊆ hits j := fun g h => ((own_iff j g).mp h).1
  have dis : ((wings j) : Set (Kid v)).PairwiseDisjoint f := by
    intro i hi k hk ne
    exact (star i k ((wing_mem _ _).mp hi) ((wing_mem _ _).mp hk) ne).mono
      inter_subset_left inter_subset_left
  have h := card_biUnion dis
  rw [eq,card_sdiff_of_subset sub] at h
  simp only [f,common_size] at h
  rw [← h,← hits_size]
  have := card_le_card sub
  omega

theorem site_product {j : Kid v} (star : Star j) (F : Site v → ℝ) :
    (∏ g, F g) = (∏ g ∈ own j, F g) * ∏ i ∈ wings j,
      ((∏ g ∈ own i, F g) * ∏ g ∈ common i j, F g) := by
  have dis : ((wings j) : Set (Kid v)).PairwiseDisjoint hits :=
    fun i hi k hk => star i k ((wing_mem _ _).mp hi) ((wing_mem _ _).mp hk)
  have eq : univ \ (wings j).biUnion hits = own j := by
    ext g
    simp [no_wing]
  rw [← prod_sdiff (subset_univ ((wings j).biUnion hits)),eq,prod_biUnion dis]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [← split_wing star i ((wing_mem _ _).mp hi),common]
  have diff : hits i \ hits j = hits i \ (hits i ∩ hits j) := by
    ext; simp
  rw [diff,prod_sdiff inter_subset_left]

end
end PC000657.Edge
#print axioms PC000657.Edge.site_product
#print axioms PC000657.Edge.hub_count
#print axioms PC000657.Edge.wing_count

-- EdgeArms.lean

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

-- EdgeSum.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem separate_sum (j : Kid v) (H : Fin 5 → ℝ) (W : Kid v → Fin 5 → Fin 5 → ℝ) :
    (∑ x : Word v, H (x j) * ∏ i ∈ wings j, W i (x j) (x i)) =
    ∑ b, H b * ∏ i ∈ wings j, ∑ a, W i b a := by
  let K (b : Fin 5) (i : Kid v) (a : Fin 5) :=
    if i = j then (if a = b then H b else (0 : ℝ)) else W i b a
  have expand (b : Fin 5) : H b * (∏ i ∈ wings j, ∑ a, W i b a) =
      ∑ x : Word v, ∏ i, K b i (x i) := by
    rw [← Fintype.prod_sum,← mul_prod_erase _ _ (mem_univ j)]
    have eq : ∑ a, K b j a = H b := by simp [K]
    rw [eq]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [K,(mem_erase.mp hi).1]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (x j)]
  · rw [← mul_prod_erase _ _ (mem_univ j)]
    have eq : K (x j) j (x j) = H (x j) := by simp [K]
    rw [eq]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [K,(mem_erase.mp hi).1]
  · intro b _ ne
    apply prod_eq_zero (mem_univ j)
    simp [K,Ne.symm ne]
  simp

def starSum (p : Pins L) (A : Minimal v) (j : Kid v) (B : Kid v → Fin 5 → Prop) : ℝ :=
  ∑ b, (if B j b then armWeight p A j b else 0) *
    ∏ i ∈ wings j, ∑ a, if B i a then wingWeight p A i j b a else 0

theorem star_sum (p : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (B : Kid v → Fin 5 → Prop) :
    (∑ x : Word v, if ∀ i, B i (x i) then localWeight p v A x else 0) =
    starSum p A j B := by
  unfold starSum
  rw [← separate_sum j (fun b => if B j b then armWeight p A j b else 0)
    (fun i b a => if B i a then wingWeight p A i j b a else 0)]
  apply sum_congr rfl
  intro x _
  split
  next h =>
    rw [star_weight p A x star,ite_eq_left (h j)]
    congr 1
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    by_cases e : i = j
    · subst i
      simp [hi]
    rw [prod_eq_zero ((wing_mem _ _).mpr e) (by simp [hi]),mul_zero]

def starZ (p q : Pins L) (A : Minimal v) (j : Kid v) :=
  ∑ c, if usable p q v c then starSum p A j (fun _ a => a ≠ c) else 0

theorem star_total (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j) :
    rootTotal p q v (localWeight p v A) = starZ p q A j := by
  unfold rootTotal starZ
  apply sum_congr rfl
  intro c _
  split
  · rw [← star_sum p A star (fun _ a => a ≠ c)]
    apply sum_congr rfl
    intro x _
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm
  rfl

theorem read_sum (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (F : Word v → Prop) [DecidablePred F] (B : Kid v → Fin 5 → Prop)
    (eq : ∀ x, F x ↔ ∀ i, B i (x i)) :
    localRead p q v A F = starSum p A j B / starZ p q A j := by
  unfold localRead
  rw [star_total p q A star,← star_sum p A star B,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : F x
  · rw [ite_eq_left h,ite_eq_left ((eq x).mp h)]
  rw [ite_eq_right h,ite_eq_right (mt (eq x).mpr h),zero_div]

def oneBan (p : Pins L) (A : Minimal v) (j : Kid v) (b : Vertex → Fin 5) :=
  starSum p A j (fun i a => a ≠ b i.val)

def twoBans (p : Pins L) (A : Minimal v) (j : Kid v) (b c : Vertex → Fin 5) :=
  starSum p A j (fun i a => a ≠ b i.val ∧ a ≠ c i.val)

theorem read_one (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (b : Vertex → Fin 5) :
    localRead p q v A (avoids v b) = oneBan p A j b / starZ p q A j :=
  read_sum p q A star _ (fun i a => a ≠ b i.val) (fun _ => Iff.rfl)

theorem read_two (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (b c : Vertex → Fin 5) :
    localRead p q v A (fun x => avoids v b x ∧ avoids v c x) =
      twoBans p A j b c / starZ p q A j := by
  apply read_sum p q A star _ (fun i a => a ≠ b i.val ∧ a ≠ c i.val)
  intro x
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem upper_star (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (s : Schedule v) (c b : Fin 5) (n : ℕ) (u : ℝ) :
    localUpper p q v A s c b n u =
      let F := s.ban c b n
      let G := s.ban c b (n+1)
      let Z := starZ p q A j
      1 - 2*u*Real.sqrt (twoBans p A j F G / Z) +
        u^2 * max (oneBan p A j F / Z) (oneBan p A j G / Z) := by
  simp only [localUpper,read_two p q A star,read_one p q A star]

end
end PC000657.Edge
#print axioms PC000657.Edge.star_sum
#print axioms PC000657.Edge.star_total
#print axioms PC000657.Edge.upper_star

-- EdgeCodes.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem five_bits : ∀ f : Fin 5 → Bool, ∃ n : Fin 32, ∀ x, n.val.testBit (Fin.val x) = f x :=
  by decide +kernel

def maskOf (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :=
  Classical.choose (five_bits (fun x => decide (σ.symm x ∈ S)))

def colors (m : Fin 32) := missing m.val

theorem colors_mem (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x : Fin 5) :
    σ x ∈ colors (maskOf σ S) ↔ x ∈ S := by
  have h := Classical.choose_spec (five_bits (fun a => decide (σ.symm a ∈ S))) (σ x)
  rw [colors,missing,mem_filter,maskOf,h,Equiv.symm_apply_apply,decide_eq_true_eq]
  simp

theorem perm_size (σ : Equiv.Perm (Fin 5)) (S T : Finset (Fin 5))
    (eq : ∀ a, σ a ∈ T ↔ a ∈ S) : T.card = S.card := by
  symm
  apply card_bij (fun a _ => σ a)
  · exact fun a h => (eq a).mpr h
  · exact fun _ _ _ _ h => σ.injective h
  intro b hb
  obtain ⟨a,rfl⟩ := σ.surjective b
  exact ⟨a,(eq a).mp hb,rfl⟩

theorem mask_size (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    (colors (maskOf σ S)).card = S.card := perm_size σ _ _ (colors_mem σ S)

theorem unary_mask (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x : Fin 5) :
    unary (colors (maskOf σ S)) (σ x) = unary S x := by
  unfold unary
  congr 1
  apply perm_size σ
  intro a
  simp only [mem_sdiff,colors_mem,mem_singleton,EmbeddingLike.apply_eq_iff_eq]

theorem binary_mask (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x y : Fin 5) :
    binary (colors (maskOf σ S)) (σ x) (σ y) = binary S x y := by
  unfold binary
  congr 1
  apply perm_size σ
  intro a
  simp only [mem_sdiff,colors_mem,mem_insert,mem_singleton,EmbeddingLike.apply_eq_iff_eq]

def pairBit (m : Fin 32) := decide ((colors m).card = 2)

def CodeOK (n d : ℕ) (ms : List (Fin 32)) : Prop :=
  ms.Pairwise (· ≤ ·) ∧ ms.length = n ∧ (ms.filter pairBit).length = d ∧
    ∀ m ∈ ms, (colors m).card = 1 ∨ (colors m).card = 2

def codeWeight (ms : List (Fin 32)) (x : Fin 5) :=
  (ms.map fun m => unary (colors m) x).prod

theorem sort_code (ms : List (Fin 32)) (h : ∀ m ∈ ms, (colors m).card = 1 ∨ (colors m).card = 2) :
    ∃ ns, CodeOK ms.length (ms.filter pairBit).length ns ∧ ∀ a, codeWeight ns a = codeWeight ms a := by
  let le := fun a b : Fin 32 => decide (a ≤ b)
  have perm := List.mergeSort_perm ms le
  have ord := List.pairwise_mergeSort (le := le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total) ms
  simp only [le,decide_eq_true_eq] at ord
  exact ⟨_,⟨ord,perm.length_eq,(perm.filter pairBit).length_eq,
    fun m hm => h m (perm.mem_iff.mp hm)⟩,fun a => (perm.map _).prod_eq⟩

theorem arm_code (p : Pins L) (A : Minimal v) (i : Kid v) (σ : Equiv.Perm (Fin 5))
    {s : ℕ} (count : (own i).card + s = branch v i) :
    ∃ ms, CodeOK (3-s) (branch v i-s) ms ∧ ∀ a, codeWeight ms (σ a) = armWeight p A i a := by
  let pins := (bansAt i).toList.map fun z => maskOf σ {pinAt p i z}
  let pairs := (own i).toList.map fun g => maskOf σ (A g).val
  have one (m) (h : m ∈ pins) : (colors m).card = 1 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rw [mask_size,card_singleton]
  have two (m) (h : m ∈ pairs) : (colors m).card = 2 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    rw [mask_size,private_list A i g (mem_toList.mp hg)]
  have h (m) (hm : m ∈ pins ++ pairs) : (colors m).card = 1 ∨ (colors m).card = 2 :=
    (List.mem_append.mp hm).imp (one m) (two m)
  obtain ⟨ms,ok,eq⟩ := sort_code _ h
  have no : pins.filter pairBit = [] := List.filter_eq_nil_iff.mpr fun m hm => by
    simp [pairBit,one m hm]
  have yes : pairs.filter pairBit = pairs := List.filter_eq_self.mpr fun m hm => by
    simp [pairBit,two m hm]
  have slots_eq : (bansAt i).card + branch v i = 3 := child_slots i
  have len : (pins ++ pairs).length = 3-s := by
    simp only [pins,pairs,List.length_append,List.length_map,length_toList]
    omega
  have cnt : ((pins ++ pairs).filter pairBit).length = branch v i-s := by
    rw [List.filter_append,no,yes,List.nil_append]
    simp only [pairs,List.length_map,length_toList]
    omega
  rw [len,cnt] at ok
  refine ⟨ms,ok,fun a => ?_⟩
  rw [eq]
  simp only [codeWeight,List.map_append,List.prod_append,pins,pairs,List.map_map,
    Function.comp_def,unary_mask,prod_map_toList,armWeight,pinWeight]

theorem diagonal_code (A : Minimal v) (i j : Kid v) (ne : i ≠ j) (σ : Equiv.Perm (Fin 5)) :
    ∃ m : Fin 32, ((link v i j = 0 ∧ m = 0) ∨ (link v i j = 1 ∧ (colors m).card = 3)) ∧
      ∀ a b, (if m = 0 then 1 else binary (colors m) (σ a) (σ b)) = diagonalWeight A i j a b := by
  rcases diagonal_forms A i j ne with ⟨z,h⟩|⟨e,T,size,h⟩
  · exact ⟨0,Or.inl ⟨z,rfl⟩,fun a b => by simp [h]⟩
  have card := (mask_size σ T).trans size
  have nz : maskOf σ T ≠ 0 := by
    intro eq
    rw [eq] at card
    exact (by decide : (colors 0).card ≠ 3) card
  exact ⟨_,Or.inr ⟨e,card⟩,fun a b => by rw [ite_eq_right nz,binary_mask,h]⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.five_bits
#print axioms PC000657.Edge.arm_code
#print axioms PC000657.Edge.diagonal_code

-- EdgeTables.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def sharedCount (j i : Kid v) :=
  if i = j then ∑ k ∈ wings j, link v k j else link v i j

theorem shared_count {j : Kid v} (star : Star j) (i : Kid v) :
    (own i).card + sharedCount j i = branch v i := by
  unfold sharedCount
  split
  · subst i; exact hub_count star
  · rename_i h; exact wing_count star i h

structure ArmTable (j : Kid v) where
  masks : Kid v → List (Fin 32)
  diag : Kid v → Fin 32
  arm : ∀ i, CodeOK (3-sharedCount j i) (branch v i-sharedCount j i) (masks i)
  center : diag j = 0
  edge : ∀ i, i ≠ j →
    (link v i j = 0 ∧ diag i = 0) ∨ (link v i j = 1 ∧ (colors (diag i)).card = 3)

namespace ArmTable
variable {j : Kid v} (T : ArmTable j)

def W (i : Kid v) (b a : Fin 5) :=
  codeWeight (T.masks i) a *
    (if T.diag i = 0 then 1 else binary (colors (T.diag i)) a b)

def count (B : Kid v → Fin 5 → Prop) :=
  ∑ b, (if B j b then codeWeight (T.masks j) b else 0) *
    ∏ i ∈ wings j, ∑ a, if B i a then T.W i b a else 0

theorem represent (p : Pins L) (A : Minimal v) (star : Star j) (σ : Equiv.Perm (Fin 5)) :
    ∃ T : ArmTable j, ∀ B : Kid v → Fin 5 → Prop,
      starSum p A j B = T.count (fun i a => B i (σ.symm a)) := by
  choose ms valid weight using fun i => arm_code p A i σ (shared_count star i)
  have diags (i : Kid v) : ∃ m : Fin 32, (i = j → m = 0) ∧
      (i ≠ j → (link v i j = 0 ∧ m = 0) ∨ (link v i j = 1 ∧ (colors m).card = 3)) ∧
      (i ≠ j → ∀ a b, (if m = 0 then 1 else binary (colors m) (σ a) (σ b)) =
        diagonalWeight A i j a b) := by
    by_cases e : i = j
    · exact ⟨0,fun _ => rfl,fun h => (h e).elim,fun h => (h e).elim⟩
    obtain ⟨m,ok,w⟩ := diagonal_code A i j e σ
    exact ⟨m,fun h => (e h).elim,fun _ => ok,fun _ => w⟩
  choose m zero ok w using diags
  let t : ArmTable j := ⟨ms,m,valid,zero j rfl,ok⟩
  refine ⟨t,fun B => ?_⟩
  unfold starSum count
  apply Fintype.sum_equiv σ
  intro b
  simp only [Equiv.symm_apply_apply,show t.masks = ms from rfl,weight]
  congr 1
  apply prod_congr rfl
  intro i hi
  apply Fintype.sum_equiv σ
  intro a
  have ne := (wing_mem i j).mp hi
  simp only [Equiv.symm_apply_apply,W,t,weight,w i ne,wingWeight]

end ArmTable
end
end PC000657.Edge
#print axioms PC000657.Edge.ArmTable.represent

-- EdgePrices.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L} {A : Minimal v}
  {σ : Equiv.Perm (Fin 5)} {m : ℕ}

namespace ArmTable
variable (T : ArmTable j)

def mass (mask : ℕ) (c : Fin 5) :=
  if c ∉ missing mask then T.count (fun _ a => a ≠ c) else 0

def total (mask : ℕ) := ∑ c, T.mass mask c

def root (mask : ℕ) (c : Fin 5) := T.mass mask c / T.total mask

def step (mask : ℕ) (s : Schedule v) (c : Fin 5) (n : ℕ) (u : ℝ) :=
  let F := s.ban c 0 n
  let G := s.ban c 0 (n+1)
  let Z := T.total mask
  1 - 2*u*Real.sqrt (T.count (fun i a => a ≠ F i.val ∧ a ≠ G i.val) / Z) +
    u^2 * max (T.count (fun i a => a ≠ F i.val) / Z) (T.count (fun i a => a ≠ G i.val) / Z)

def price (mask : ℕ) {o : ℕ} (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (u : ℝ) (c : Fin 5) :=
  ν.E fun k => ∑ n ∈ range (orders k).n,
    (degree (L.erase v.val) ((orders k).site n) : ℝ) * T.step mask (orders k) c n u

def Represents (p : Pins L) (A : Minimal v) (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∀ B : Kid v → Fin 5 → Prop, starSum p A j B = T.count (fun i a => B i (σ.symm a))

variable {T} (rep : T.Represents p A σ) (use : ∀ c, usable p q v c ↔ σ c ∉ missing m)
include rep use

theorem total_eq : starZ p q A j = T.total m := by
  unfold starZ total
  apply Fintype.sum_equiv σ
  intro c
  simp only [mass,use,rep (fun _ a => a ≠ c),Ne,Equiv.symm_apply_eq]

theorem root_eq (star : Star j) (c : Fin 5) : localRoot p q v A c = T.root m (σ c) := by
  rw [localRoot,read_one p q A star,oneBan,total_eq rep use,root,mass]
  simp only [use,rep (fun _ a => a ≠ c),Ne,Equiv.symm_apply_eq]
  split <;> simp

theorem step_eq (star : Star j) (s : Schedule v) (c a : Fin 5) (zero : σ a = 0)
    (n : ℕ) (u : ℝ) : localUpper p q v A s c a n u = T.step m s (σ c) n u := by
  have ban (k : ℕ) (z : Vertex) : σ (s.ban c a k z) = s.ban (σ c) 0 k z := by
    unfold Schedule.ban
    split <;> simp [zero]
  rw [upper_star p q A star,total_eq rep use]
  unfold twoBans oneBan step
  simp only [show ∀ B, starSum p A j B = _ from rep, Ne,Equiv.symm_apply_eq,ban]

theorem price_eq (star : Star j) {o : ℕ} (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (c a : Fin 5) (zero : σ a = 0) (u : ℝ) :
    localPrice p q v A ν orders u c a = T.price m ν orders u (σ c) := by
  simp only [localPrice,price,step_eq rep use star _ c a zero]

end ArmTable
end
end PC000657.Edge

-- EdgeReduction.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L} {y : exterior L}

def remaining (m : ℕ) := (other 0 1).filter (fun c => c ∉ missing m)

def TableTest (e : Entry) (b : Panel) {o : ℕ} (ν : Mix (Fin o))
    (orders : Fin o → Schedule v) (T : ArmTable j) : Prop :=
  let m := e.key.mask
  ∃ (C : Fin 5 → ℝ) (s d : ℝ),
    (∀ a ∈ remaining m, 0 ≤ C a) ∧
    (∑ a : ↥(remaining m), (C a.val - d)) = 0 ∧
    (∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 →
      Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
        (T.root m 0) (T.root m 1) (C 1) d
        (fun a : ↥(remaining m) => T.root m a.val - s)
        (fun a : ↥(remaining m) => C a.val - d) z ≤ -1/125) ∧
    (∀ a, a ≠ 0 → a ∉ missing m → T.price m ν orders (e.U/100) a ≤ C a)

def TableBound (e : Entry) (b : Panel) : Prop :=
  ∀ {L : Finset Vertex} (v : L), Layout v e.key →
    ∃ (j : Kid v) (_ : Star j) (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v),
      ∀ T : ArmTable j, TableTest e b ν orders T

theorem witness_of_tables {e : Entry} {b : Panel} (test : TableBound e b) :
    WitnessRows e b := by
  intro L v y p q edge fit
  obtain ⟨layout,σ,zero,one,bans⟩ := fit
  obtain ⟨j,star,o,ν,orders,rows⟩ := test v layout
  have ne : p v y ≠ q v y := by
    intro h
    rw [h,one] at zero
    contradiction
  have use (a : Fin 5) : usable p q v a ↔ σ a ∉ missing e.key.mask :=
    (usable_iff edge ne a).trans (not_congr (bans a).symm)
  have pal (a : Fin 5) : a ∈ palette p q v y ↔ σ a ∈ remaining e.key.mask := by
    simp only [palette,remaining,mem_filter,other,mem_erase,mem_univ,use,
      ← zero,← one,Ne,EmbeddingLike.apply_eq_iff_eq]
  let τ : ↥(palette p q v y) ≃ ↥(remaining e.key.mask) := Equiv.subtypeEquiv σ pal
  refine ⟨o,ν,orders,?_⟩
  intro A
  obtain ⟨T,rep⟩ := ArmTable.represent p A star σ
  have h : T.Represents p A σ := rep
  obtain ⟨C,s,d,pos,sum,score,price⟩ := rows T
  refine ⟨fun a => C (σ a),s,d,fun a ha => pos _ ((pal a).mp ha),?_,?_,?_⟩
  · exact (Fintype.sum_equiv τ _ (fun a => C a.val - d) (fun _ => rfl)).trans sum
  · intro z hz
    specialize score z hz
    simp only [ArmTable.root_eq h use star,zero,one]
    apply le_trans _ score
    apply le_of_eq
    unfold Mix.score Mix.dual
    congr 1
    congr 1
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  intro a ha good
  rw [ArmTable.price_eq h use star ν orders a _ zero]
  exact price _ (fun eq => ha (σ.injective (eq.trans zero.symm))) ((use a).mp good)

theorem joint_of_tables (tests : ∀ e ∈ book, ∀ b ∈ e.panels, TableBound e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_book fun e he b hb => witness_of_tables (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.witness_of_tables
#print axioms PC000657.Edge.joint_of_tables

-- EdgeIndex.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey}

abbrev Pos (c : CaseKey) := Fin c.k

def CaseKey.deg (c : CaseKey) (i : Pos c) :=
  if i.val = 0 then c.d else if i.val = 1 then c.h else c.l

def CaseKey.side (c : CaseKey) (i : Pos c) := if i.val = 0 then c.e else c.f

structure Indexing (v : L) (c : CaseKey) where
  atPos : Pos c ≃ Kid v
  mid : Pos c
  middle : mid.val = if c.k = 1 then 0 else 1
  star : Star (atPos mid)
  deg : ∀ i, branch v (atPos i) = c.deg i
  side : ∀ i, i ≠ mid → link v (atPos i) (atPos mid) = c.side i

theorem index_layout (h : Layout v c) : Nonempty (Indexing v c) := by
  cases h with
  | single m i cover =>
    have bij : Function.Bijective (fun _ : Fin 1 => i) := by
      refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,?_⟩⟩
      have hz := mem_attach (children v) z
      rw [cover,mem_singleton] at hz
      exact hz.symm
    refine ⟨⟨Equiv.ofBijective _ bij,(0 : Fin 1),rfl,star_single i cover,?_,?_⟩⟩
    · intro a
      change Fin 1 at a
      fin_cases a; rfl
    intro a ne
    exact (ne (Subsingleton.elim (α := Fin 1) _ _)).elim
  | pair m i j ij cover =>
    let f : Fin 2 → Kid v := ![i,j]
    have bij : Function.Bijective f := by
      constructor
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [f,ij,Ne.symm ij]
      intro z
      have hz := mem_attach (children v) z
      rw [cover,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    refine ⟨⟨Equiv.ofBijective f bij,(1 : Fin 2),rfl,star_pair i j cover,?_,?_⟩⟩
    · intro a
      change Fin 2 at a
      fin_cases a <;> rfl
    intro a ne
    change Fin 2 at a
    fin_cases a
    · rfl
    exact (ne rfl).elim
  | triple i j k ij ik jk cover opp =>
    let f : Fin 3 → Kid v := ![i,j,k]
    have bij : Function.Bijective f := by
      constructor
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [f,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
      intro z
      have hz := mem_attach (children v) z
      rw [cover,mem_insert,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    refine ⟨⟨Equiv.ofBijective f bij,(1 : Fin 3),rfl,star_triple i j k cover opp,?_,?_⟩⟩
    · intro a
      change Fin 3 at a
      fin_cases a <;> rfl
    intro a ne
    change Fin 3 at a
    fin_cases a
    · rfl
    · exact (ne rfl).elim
    exact flag_symm v k.val j.val

end
end PC000657.Edge
#print axioms PC000657.Edge.index_layout

-- EdgeFixed.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey} {j : Pos c}

def outerPos (j : Pos c) := (univ : Finset (Pos c)).erase j

def incidence (j i : Pos c) :=
  if i = j then ∑ k ∈ outerPos j, c.side k else c.side i

structure FixedTable (j : Pos c) where
  masks : Pos c → List (Fin 32)
  diag : Pos c → Fin 32
  arm : ∀ i, CodeOK (3-incidence j i) (c.deg i-incidence j i) (masks i)
  center : diag j = 0
  edge : ∀ i, i ≠ j →
    (c.side i = 0 ∧ diag i = 0) ∨ (c.side i = 1 ∧ (colors (diag i)).card = 3)

namespace FixedTable
variable (T : FixedTable j)

def count (B : Pos c → Fin 5 → Prop) :=
  ∑ b, (if B j b then codeWeight (T.masks j) b else 0) *
    ∏ i ∈ outerPos j, ∑ a, if B i a then codeWeight (T.masks i) a *
      (if T.diag i = 0 then 1 else binary (colors (T.diag i)) a b) else 0

def mass (a : Fin 5) :=
  if a ∉ missing c.mask then T.count (fun _ x => x ≠ a) else 0
def total := ∑ a, T.mass a
def root (a : Fin 5) := T.mass a / T.total

end FixedTable

namespace Indexing
variable (I : Indexing v c)

theorem outer_iff (i : Pos c) :
    I.atPos i ∈ wings (I.atPos I.mid) ↔ i ∈ outerPos I.mid := by
  simp [wing_mem,outerPos]

theorem incidence_eq (i : Pos c) :
    sharedCount (I.atPos I.mid) (I.atPos i) = incidence I.mid i := by
  simp only [sharedCount,incidence,EmbeddingLike.apply_eq_iff_eq]
  split
  · symm
    apply sum_bij (fun k _ => I.atPos k)
    · exact fun k hk => (I.outer_iff k).mpr hk
    · exact fun _ _ _ _ eq => I.atPos.injective eq
    · intro x hx
      obtain ⟨k,rfl⟩ := I.atPos.surjective x
      exact ⟨k,(I.outer_iff k).mp hx,rfl⟩
    exact fun k hk => (I.side k (mem_erase.mp hk).1).symm
  · exact I.side i ‹_›

variable (T : ArmTable (I.atPos I.mid))

def fixed : FixedTable I.mid where
  masks i := T.masks (I.atPos i)
  diag i := T.diag (I.atPos i)
  arm i := by
    have h := T.arm (I.atPos i)
    rw [I.deg,I.incidence_eq] at h
    exact h
  center := T.center
  edge i ne := by
    have h := T.edge (I.atPos i) (fun e => ne (I.atPos.injective e))
    rw [I.side i ne] at h
    exact h

theorem fixed_count (B : Kid v → Fin 5 → Prop) :
    (I.fixed T).count (fun i => B (I.atPos i)) = T.count B := by
  unfold FixedTable.count ArmTable.count
  apply sum_congr rfl
  intro b _
  refine congrArg (fun r : ℝ => (if B (I.atPos I.mid) b then
    codeWeight (T.masks (I.atPos I.mid)) b else 0) * r) ?_
  apply prod_bij (fun i _ => I.atPos i)
  · exact fun i hi => (I.outer_iff i).mpr hi
  · exact fun _ _ _ _ eq => I.atPos.injective eq
  · intro x hx
    obtain ⟨i,rfl⟩ := I.atPos.surjective x
    exact ⟨i,(I.outer_iff i).mp hx,rfl⟩
  exact fun _ _ => rfl

theorem fixed_mass (a : Fin 5) : (I.fixed T).mass a = T.mass c.mask a := by
  unfold FixedTable.mass ArmTable.mass
  split
  · exact I.fixed_count T (fun _ x => x ≠ a)
  rfl

theorem fixed_total : (I.fixed T).total = T.total c.mask :=
  sum_congr rfl fun a _ => I.fixed_mass T a

theorem fixed_root (a : Fin 5) : (I.fixed T).root a = T.root c.mask a := by
  rw [FixedTable.root,ArmTable.root,I.fixed_mass,I.fixed_total]

end Indexing
end
end PC000657.Edge
#print axioms PC000657.Edge.Indexing.fixed_count

-- EdgeAverage.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey} {j : Pos c}

abbrev Orders (c : CaseKey) := Equiv.Perm (Pos c)

def switchColor (π : Orders c) (a : Fin 5) (n : ℕ) (i : Pos c) :=
  if (π.symm i).val < n then (0 : Fin 5) else a

namespace FixedTable
variable (T : FixedTable j)

def step (π : Orders c) (a : Fin 5) (n : ℕ) (u : ℝ) :=
  let F := switchColor π a n
  let G := switchColor π a (n+1)
  1 - 2*u*Real.sqrt (T.count (fun i x => x ≠ F i ∧ x ≠ G i) / T.total) +
    u^2 * max (T.count (fun i x => x ≠ F i) / T.total)
      (T.count (fun i x => x ≠ G i) / T.total)

def average (u : ℝ) (a : Fin 5) :=
  ∑ π : Orders c, (Fintype.card (Orders c) : ℝ)⁻¹ *
    ∑ t : Pos c, (c.deg (π t) : ℝ) * T.step π a t.val u

end FixedTable

def uniformOrders (c : CaseKey) : Mix (Fin (Fintype.card (Orders c))) where
  w _ := (Fintype.card (Orders c) : ℝ)⁻¹
  pos _ := by positivity
  norm := by
    have pos : (0 : ℝ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
    simp [ne_of_gt pos]

namespace Indexing
variable (I : Indexing v c)

def routeOrder (π : Orders c) : Schedule v where
  n := c.k
  site n := if h : n < c.k then (I.atPos (π ⟨n,h⟩)).val else v.val
  hit n h := by
    rw [dite_eq_left h]
    exact mem_filter.mp (I.atPos (π ⟨n,h⟩)).property
  covers x hx near := by
    let i : Kid v := ⟨x,mem_filter.mpr ⟨hx,near⟩⟩
    let t := π.symm (I.atPos.symm i)
    refine ⟨t.val,t.isLt,?_⟩
    rw [dite_eq_left t.isLt]
    change (I.atPos (π t)).val = x
    simp [t,i]

theorem route_site (π : Orders c) (t : Pos c) :
    (I.routeOrder π).site t.val = (I.atPos (π t)).val := by
  simp [routeOrder,t.isLt]

theorem switched (π : Orders c) (n : ℕ) (i : Pos c) :
    (∃ t < n, (I.routeOrder π).site t = (I.atPos i).val) ↔ (π.symm i).val < n := by
  constructor
  · rintro ⟨t,ht,eq⟩
    by_cases h : t < c.k
    · let k : Pos c := ⟨t,h⟩
      have e : π k = i := I.atPos.injective (Subtype.ext ((I.route_site π k).symm.trans eq))
      rw [← e,Equiv.symm_apply_apply]
      exact ht
    have := (π.symm i).isLt
    omega
  intro h
  exact ⟨_,h,by rw [I.route_site,Equiv.apply_symm_apply]⟩

theorem route_ban (π : Orders c) (n : ℕ) (i : Pos c) (a : Fin 5) :
    (I.routeOrder π).ban a 0 n (I.atPos i).val = switchColor π a n i := by
  simp only [Schedule.ban,switchColor,I.switched]

variable (T : ArmTable (I.atPos I.mid))

theorem fixed_step (π : Orders c) (a : Fin 5) (n : ℕ) (u : ℝ) :
    (I.fixed T).step π a n u = T.step c.mask (I.routeOrder π) a n u := by
  simp only [FixedTable.step,ArmTable.step,← I.fixed_count T,I.fixed_total,I.route_ban]

def schedules (k : Fin (Fintype.card (Orders c))) :=
  I.routeOrder ((Fintype.equivFin (Orders c)).symm k)

theorem average_eq (a : Fin 5) (u : ℝ) :
    (I.fixed T).average u a = T.price c.mask (uniformOrders c) I.schedules u a := by
  unfold FixedTable.average ArmTable.price Mix.E
  apply Fintype.sum_equiv (Fintype.equivFin (Orders c))
  intro π
  simp only [uniformOrders,schedules,Equiv.symm_apply_apply]
  congr 1
  change _ = ∑ n ∈ range c.k, _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [I.fixed_step,I.route_site,← I.deg]

end Indexing
end
end PC000657.Edge
#print axioms PC000657.Edge.Indexing.average_eq

-- EdgeFinite.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section

/-- Only the key and the panel occur here. No lattice region, pin map or schedule is supplied. -/
def FixedTest (e : Entry) (b : Panel) {j : Pos e.key} (T : FixedTable j) : Prop :=
  let m := e.key.mask
  ∃ (C : Fin 5 → ℝ) (s d : ℝ),
    (∀ a ∈ remaining m, 0 ≤ C a) ∧
    (∑ a : ↥(remaining m), (C a.val - d)) = 0 ∧
    (∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 →
      Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
        (T.root 0) (T.root 1) (C 1) d
        (fun a : ↥(remaining m) => T.root a.val - s)
        (fun a : ↥(remaining m) => C a.val - d) z ≤ -1/125) ∧
    (∀ a, a ≠ 0 → a ∉ missing m → T.average (e.U/100) a ≤ C a)

def FixedBound (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, FixedTest e b T

theorem tables_of_fixed {e : Entry} {b : Panel} (test : FixedBound e b) : TableBound e b := by
  intro L v layout
  obtain ⟨I⟩ := index_layout layout
  refine ⟨_,I.star,_,uniformOrders e.key,I.schedules,fun T => ?_⟩
  have h := test I.mid I.middle (I.fixed T)
  simp only [FixedTest,I.fixed_root,I.average_eq] at h
  exact h

theorem joint_of_fixed (tests : ∀ e ∈ book, ∀ b ∈ e.panels, FixedBound e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_tables fun e he b hb => tables_of_fixed (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_fixed

-- EdgeRounding.lean

namespace PC000657.Edge.FixedTable
open Finset
open scoped Classical
noncomputable section
variable {c : CaseKey} {j : Pos c} (T : FixedTable j)

def commonMass (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.count (fun i x => x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i)

def switchMass (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.count (fun i x => x ≠ switchColor π a n i)

def numerator (π : Orders c) (a : Fin 5) (n : ℕ) (U : ℕ) : ℝ :=
  let s := ⌊Real.sqrt (1000^2 * T.commonMass π a n * T.total)⌋₊
  50000*T.total - U*(s : ℝ) + 5*(U : ℝ)^2*max (T.switchMass π a n) (T.switchMass π a (n+1))

theorem count_nonneg (B : Pos c → Fin 5 → Prop) : 0 ≤ T.count B := by
  have code (ms : List (Fin 32)) (a : Fin 5) : 0 ≤ codeWeight ms a := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.cast_nonneg _
  apply sum_nonneg
  intro b _
  apply mul_nonneg (ite_nonneg (code _ _) le_rfl)
  apply prod_nonneg
  intro i _
  exact sum_nonneg fun a _ => ite_nonneg
    (mul_nonneg (code _ _) (ite_nonneg zero_le_one (Nat.cast_nonneg _))) le_rfl

theorem step_bound (hz : 0 < T.total) (π : Orders c) (a : Fin 5) (n : ℕ) (U : ℕ) :
    T.step π a n (U/100) ≤ T.numerator π a n U / (50000*T.total) := by
  have hq : 0 ≤ T.commonMass π a n := T.count_nonneg _
  have h : 0 ≤ 1000^2 * T.commonMass π a n * T.total := by positivity
  simp only [step,max_div_div_right hz.le,numerator]
  apply Mix.roundStep _ _ _ _ _ hz (Nat.cast_nonneg _)
  exact ((sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mpr
    (Nat.floor_le (Real.sqrt_nonneg _))).trans_eq (Real.sq_sqrt h)

def charge (U : ℕ) (a : Fin 5) :=
  ⌈(∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℝ) * T.numerator π a t.val U) /
    (50 * (Fintype.card (Orders c) : ℝ))⌉₊

theorem charge_bound (hz : 0 < T.total) (a : Fin 5) (U : ℕ) :
    T.average (U/100) a ≤ T.charge U a / (1000*T.total) := by
  have hn : (0 : ℝ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [sum_div,sum_div]
  apply sum_le_sum
  intro π _
  rw [mul_sum,sum_div,sum_div]
  apply sum_le_sum
  intro t _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (T.step_bound hz π a t.val U) (Nat.cast_nonneg _))
    (by positivity)) ?_
  exact le_of_eq (by ring)

end
end PC000657.Edge.FixedTable
#print axioms PC000657.Edge.FixedTable.charge_bound

-- EdgeChecks.lean

namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {c : CaseKey} {j : Pos c}

theorem finite_tables (j : Pos c) : Finite (FixedTable j) := by
  let encode (T : FixedTable j) :=
    (T.diag,fun (i : Pos c) (t : Fin 3) => (T.masks i)[t.val]?)
  apply Finite.of_injective encode
  intro T U eq
  have diag : T.diag = U.diag := congrArg Prod.fst eq
  have masks : T.masks = U.masks := by
    funext i
    have h := (T.arm i).2.1
    apply List.ext_getElem (h.trans (U.arm i).2.1.symm)
    intro n ht hu
    have same := congrFun (congrFun (congrArg Prod.snd eq) i) (⟨n,by omega⟩ : Fin 3)
    change (T.masks i)[n]? = (U.masks i)[n]? at same
    rw [List.getElem?_eq_getElem ht,List.getElem?_eq_getElem hu] at same
    exact Option.some.inj same
  cases T
  cases U
  congr

abbrev Rest (c : CaseKey) := ↥(remaining c.mask)

def meanRest (c : CaseKey) (f : Fin 5 → ℝ) :=
  (∑ a : Rest c, f a.val) / (Fintype.card (Rest c) : ℝ)

theorem mean_zero (c : CaseKey) (f : Fin 5 → ℝ) :
    ∑ a : Rest c, (f a.val - meanRest c f) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,meanRest]
  by_cases h : Fintype.card (Rest c) = 0
  · have empty := Fintype.card_eq_zero_iff.mp h
    simp
  have ne : (Fintype.card (Rest c) : ℝ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

namespace FixedTable
variable (T : FixedTable j)

def cost (U : ℕ) (a : Fin 5) :=
  if a ∉ missing c.mask then (T.charge U a : ℝ) / (1000*T.total) else 0

def endpoint (U : ℕ) (b : Panel) (z : ℕ) :=
  Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
    (T.root 0) (T.root 1) (T.cost U 1) (meanRest c (T.cost U))
    (fun a : Rest c => T.root a.val - meanRest c T.root)
    (fun a : Rest c => T.cost U a.val - meanRest c (T.cost U)) (z/1000)

def passes (U : ℕ) (b : Panel) : Prop :=
  0 < T.total ∧ T.endpoint U b b.lo ≤ -1/125 ∧ T.endpoint U b b.hi ≤ -1/125

end FixedTable

def FiniteChecks (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, T.passes e.U b

theorem fixed_of_checks {e : Entry} {b : Panel} (h : FiniteChecks e b) : FixedBound e b := by
  intro j hj T
  obtain ⟨hz,left,right⟩ := h j hj T
  refine ⟨T.cost e.U,meanRest e.key T.root,meanRest e.key (T.cost e.U),?_,
    mean_zero _ _,?_,?_⟩
  · intro a _
    unfold FixedTable.cost
    split
    · positivity
    exact le_rfl
  · intro z he
    rcases he with rfl|rfl
    · exact left
    exact right
  intro a _ good
  rw [FixedTable.cost,ite_eq_left good]
  exact T.charge_bound hz a e.U

theorem joint_of_checks (tests : ∀ e ∈ book, ∀ b ∈ e.panels, FiniteChecks e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_fixed fun e he b hb => fixed_of_checks (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.finite_tables
#print axioms PC000657.Edge.joint_of_checks

-- EdgeInteger.lean

namespace PC000657.Edge
open Finset
open scoped Classical

def ceilDiv (a b : ℤ) := -((-a) / b)

theorem ceilDiv_le (a b n : ℤ) (hb : 0 < b) : ceilDiv a b ≤ n ↔ a ≤ n*b := by
  rw [ceilDiv,neg_le,Int.le_ediv_iff_mul_le hb,neg_mul,neg_le_neg_iff]

theorem ceil_nat (a b : ℤ) (hb : 0 < b) :
    ⌈(a : ℝ) / b⌉₊ = (ceilDiv a b).toNat := by
  have hr : (0 : ℝ) < b := by exact_mod_cast hb
  have eq (n : ℕ) : ⌈(a : ℝ) / b⌉₊ ≤ n ↔ (ceilDiv a b).toNat ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ hr,Int.toNat_le,ceilDiv_le _ _ _ hb]
    norm_cast
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

namespace FixedTable
variable {c : CaseKey} {j : Pos c} (T : FixedTable j)

def iarm (ms : List (Fin 32)) (a : Fin 5) :=
  (ms.map fun m => (colors m \ {a}).card).prod

def icount (B : Pos c → Fin 5 → Bool) :=
  ∑ b, (if B j b then iarm (T.masks j) b else 0) *
    ∏ i ∈ outerPos j, ∑ a, if B i a then iarm (T.masks i) a *
      (if T.diag i = 0 then 1 else (colors (T.diag i) \ {a,b}).card) else 0

theorem cast_icount (B : Pos c → Fin 5 → Bool) (P : Pos c → Fin 5 → Prop)
    (eq : ∀ i a, B i a = true ↔ P i a) : (T.icount B : ℝ) = T.count P := by
  simp only [icount,count,iarm,codeWeight,unary,binary,Nat.cast_sum,Nat.cast_prod,
    Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_list_prod,
    List.map_map,Function.comp_def,eq]

def imass (a : Fin 5) :=
  if a ∉ missing c.mask then T.icount (fun _ x => decide (x ≠ a)) else 0
def itotal := ∑ a, T.imass a

theorem cast_imass (a : Fin 5) : (T.imass a : ℝ) = T.mass a := by
  unfold imass mass
  split
  · exact T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  simp

theorem cast_itotal : (T.itotal : ℝ) = T.total := by
  simp only [itotal,total,Nat.cast_sum,cast_imass]

def iswitch (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.icount (fun i x => decide (x ≠ switchColor π a n i))

def icommon (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.icount (fun i x => decide (x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i))

def inum (π : Orders c) (a : Fin 5) (n U : ℕ) : ℤ :=
  let s := Nat.sqrt (1000^2 * T.icommon π a n * T.itotal)
  50000*(T.itotal : ℤ) - U*(s : ℤ) + 5*(U : ℤ)^2*max (T.iswitch π a n) (T.iswitch π a (n+1))

theorem cast_inum (π : Orders c) (a : Fin 5) (n U : ℕ) :
    (T.inum π a n U : ℝ) = T.numerator π a n U := by
  have eq (k) : (T.iswitch π a k : ℝ) = T.switchMass π a k :=
    T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  have com : (T.icommon π a n : ℝ) = T.commonMass π a n :=
    T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  have rad : 1000^2 * T.commonMass π a n * T.total =
      ((1000^2 * T.icommon π a n * T.itotal : ℕ) : ℝ) := by
    push_cast
    rw [com,cast_itotal]
    norm_num
  simp only [numerator,rad,Real.nat_floor_real_sqrt_eq_nat_sqrt,inum]
  push_cast
  simp only [eq,cast_itotal]

def icharge (U : ℕ) (a : Fin 5) :=
  (ceilDiv (∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℤ) * T.inum π a t.val U)
    (50 * (Fintype.card (Orders c) : ℤ))).toNat

theorem icharge_eq (U : ℕ) (a : Fin 5) : T.icharge U a = T.charge U a := by
  have hn : (0 : ℤ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  rw [icharge,← ceil_nat _ _ (by positivity),charge]
  push_cast
  simp only [cast_inum]

end FixedTable
end PC000657.Edge
#print axioms PC000657.Edge.FixedTable.icharge_eq

-- EdgeIntScore.lean

namespace PC000657.Edge
open Finset
variable {J : Type} [Fintype J]

def intScore (w Q Z A B P S c M V T L N R r : ℤ) (X Y : J → ℤ) : ℤ :=
  let H := Q*A-r*Z-(Q-r)*B
  let W := (Q-r)*w*Q^2*Z+c*w*Q^2-R*(2*Q-r)*S+T*H*Q*w+(M*B-V*Z)*w*Q^2
  let G := (Q-r)*(R*S-w*Q^2*Z)+V*B*w*Q^2+L*H*w*Q
  let D := ∑ j, (N*(w*X j-P)+w*Y j-S)^2
  G + ceilDiv (W^2) (4*M*w*Q^2*Z) + ceilDiv (R*Q*D) (4*N*w*Z)

theorem ceil_bound (x y : ℤ) (hy : 0 < y) : x ≤ ceilDiv x y * y :=
  (ceilDiv_le _ _ _ hy).mp le_rfl

set_option maxHeartbeats 1200000 in
theorem intScore_sound (w Q Z A B P S c M V T L N R r : ℤ) (X Y : J → ℤ)
    (hw : 0 < w) (hq : 0 < Q) (hz : 0 < Z) (hm : 0 < M) (hn : 0 < N)
    (test : 125 * intScore w Q Z A B P S c M V T L N R r X Y ≤ -(w*Q^3*Z)) :
    Mix.score (M/(Q : ℝ)) (V/(Q : ℝ)) (T/(Q : ℝ)) (L/(Q : ℝ)) (N/(Q : ℝ))
      (R/(Q : ℝ)) (A/(Z : ℝ)) (B/(Z : ℝ)) ((c : ℝ)/(Q*(Z : ℝ)))
      ((S : ℝ)/(w*(Q : ℝ)*Z)) (fun j => X j/(Z : ℝ)-P/(w*(Z : ℝ)))
      (fun j => Y j/(Q*(Z : ℝ))-S/(w*(Q : ℝ)*Z)) (r/(Q : ℝ)) ≤ -1/125 := by
  let H := Q*A-r*Z-(Q-r)*B
  let W := (Q-r)*w*Q^2*Z+c*w*Q^2-R*(2*Q-r)*S+T*H*Q*w+(M*B-V*Z)*w*Q^2
  let G := (Q-r)*(R*S-w*Q^2*Z)+V*B*w*Q^2+L*H*w*Q
  let D := ∑ j, (N*(w*X j-P)+w*Y j-S)^2
  let u := ceilDiv (W^2) (4*M*w*Q^2*Z)
  let v := ceilDiv (R*Q*D) (4*N*w*Z)
  have up : W^2 ≤ u*(4*M*w*Q^2*Z) := ceil_bound _ _ (by positivity)
  have vp : R*Q*D ≤ v*(4*N*w*Z) := ceil_bound _ _ (by positivity)
  apply Mix.scaled w Q Z A B P S c M V T L N R r (fun j => X j) (fun j => Y j)
    (by exact_mod_cast hw) (by exact_mod_cast hq) (by exact_mod_cast hz)
    (by exact_mod_cast hm) (by exact_mod_cast hn) H W G u v
  · unfold H; push_cast; rfl
  · unfold W; push_cast; rfl
  · unfold G; push_cast; rfl
  · exact_mod_cast up
  · have real := Int.cast_le (R := ℝ) |>.mpr vp
    unfold D at real
    push_cast at real
    exact real
  · rw [le_div_iff₀ (by norm_num),mul_comm _ (125 : ℝ)]
    change 125 * (G+u+v) ≤ -(w*Q^3*Z) at test
    exact_mod_cast test

end PC000657.Edge
#print axioms PC000657.Edge.intScore_sound

-- EdgeVerify.lean

namespace PC000657.Edge
open Finset
open scoped Classical
variable {c : CaseKey} {j : Pos c}

namespace FixedTable
variable (T : FixedTable j)

def icost (U : ℕ) (a : Fin 5) : ℤ :=
  if a ∉ missing c.mask then T.icharge U a else 0

def value (U : ℕ) (b : Panel) (z : ℕ) : ℤ :=
  let X := fun a : Rest c => (T.imass a.val : ℤ)
  let Y := fun a : Rest c => T.icost U a.val
  intScore (Fintype.card (Rest c)) 1000 T.itotal (T.imass 0) (T.imass 1)
    (∑ a, X a) (∑ a, Y a) (T.icost U 1) b.M b.V b.T b.B b.N b.hi z X Y

def limit : ℤ := -((Fintype.card (Rest c) : ℤ)*1000^3*T.itotal)

theorem cost_eq (U : ℕ) (a : Fin 5) : (T.icost U a : ℝ) / (1000*T.total) = T.cost U a := by
  unfold icost cost
  split <;> simp [icharge_eq]

theorem mean_eq (f : Fin 5 → ℝ) (D : ℝ) :
    (∑ a : Rest c, f a.val) / ((Fintype.card (Rest c) : ℝ) * D) =
      meanRest c (fun a => f a / D) := by
  rw [meanRest,← sum_div]
  ring

set_option maxHeartbeats 800000 in
theorem endpoint_ok (U : ℕ) (b : Panel) (z : ℕ)
    (hw : 0 < Fintype.card (Rest c)) (hz : 0 < T.itotal)
    (hm : 0 < b.M) (hn : 0 < b.N)
    (test : 125 * T.value U b z ≤ T.limit) : T.endpoint U b z ≤ -1/125 := by
  have h := intScore_sound (J := Rest c) (Fintype.card (Rest c)) 1000 T.itotal
    (T.imass 0) (T.imass 1)
    (∑ a : Rest c, (T.imass a.val : ℤ)) (∑ a : Rest c, T.icost U a.val) (T.icost U 1)
    b.M b.V b.T b.B b.N b.hi z (fun a => T.imass a.val) (fun a => T.icost U a.val)
    (by exact_mod_cast hw) (by decide) (by exact_mod_cast hz)
    (by exact_mod_cast hm) (by exact_mod_cast hn) test
  push_cast at h
  simp only [cast_itotal,cast_imass] at h
  have pc : (∑ a : Rest c, (T.icost U a.val : ℝ)) /
      ((Fintype.card (Rest c) : ℝ)*1000*T.total) = meanRest c (T.cost U) := by
    rw [mul_assoc,mean_eq (c := c) (fun a => (T.icost U a : ℝ))]
    simp only [T.cost_eq]
  rw [mean_eq (c := c) T.mass,pc] at h
  simp only [cost_eq] at h
  exact h

def verify (U : ℕ) (b : Panel) : Bool :=
  decide (0 < Fintype.card (Rest c) ∧ 0 < T.itotal ∧ 0 < b.M ∧ 0 < b.N ∧
    125 * T.value U b b.lo ≤ T.limit ∧ 125 * T.value U b b.hi ≤ T.limit)

theorem verify_sound (U : ℕ) (b : Panel) (h : T.verify U b = true) : T.passes U b := by
  obtain ⟨hw,hz,hm,hn,left,right⟩ := of_decide_eq_true h
  refine ⟨?_,T.endpoint_ok U b _ hw hz hm hn left,T.endpoint_ok U b _ hw hz hm hn right⟩
  rw [← T.cast_itotal]
  exact_mod_cast hz

end FixedTable

def IntegerChecks (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, T.verify e.U b = true

theorem joint_of_integer (tests : ∀ e ∈ book, ∀ b ∈ e.panels, IntegerChecks e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_checks fun e he b hb j hj T => T.verify_sound _ _ (tests e he b hb j hj T)

end PC000657.Edge
#print axioms PC000657.Edge.FixedTable.verify_sound
#print axioms PC000657.Edge.joint_of_integer
