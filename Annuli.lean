module
public import Layers
@[expose] public section
namespace PC000657.Strip
open Finset Transfer
variable {L P U : Finset Vertex}

/-- Only the exposed part of the removed prefix needs to be measured. -/
theorem rim_cut (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (i : P ⊆ L) (k : U ⊆ L \ P) {T : Finset Vertex} (j : T ⊆ L)
    (rim : ∀ z : exterior (L \ P), z.val ∈ P → z.val ∈ T)
    (common : ∀ z : exterior L, z.val ∈ exterior (L \ P) → s z = t z)
    (D : ℝ)
    (later : ∀ (u v : Coloring (exterior (L \ P))), (extensions u).Nonempty →
      (extensions v).Nonempty → (∀ z : exterior (L \ P), z.val ∉ P → u z = v z) →
      marginalTV k u v ≤ D)
    (ht : (extensions t).Nonempty) :
    marginalTV (k.trans sdiff_subset) s t ≤ D * marginalTV j s t := by
  classical
  let good (u : Coloring (exterior L)) := u = s ∨ u = t
  have same (u v : Coloring (exterior L)) (hu : good u) (hv : good v)
      (σ r : Coloring L) (z : exterior (L \ P)) (hz : z.val ∉ P) :
      pin u (proj i σ) z = pin v (proj i r) z := by
    unfold pin
    rw [dite_eq_right hz, dite_eq_right hz]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact common _ z.property
    · exact (common _ z.property).symm
    · rfl
  have pick (a : Coloring T) :
      ∃ u σ, good u ∧ σ ∈ extensions u ∧
        (∀ v r, good v → r ∈ extensions v → proj j r = a → proj j σ = a) := by
    by_cases h : ∃ v r, good v ∧ r ∈ extensions v ∧ proj j r = a
    · obtain ⟨v,r,hv,hr,e⟩ := h
      exact ⟨v,r,hv,hr,fun _ _ _ _ _ => e⟩
    obtain ⟨r,hr⟩ := hs
    exact ⟨s,r,Or.inl rfl,hr,fun v σ hv hσ e => (h ⟨v,σ,hv,hσ,e⟩).elim⟩
  choose u σ hu hσ eq using pick
  let K (a : Coloring T) := marginalMass k (pin (u a) (proj i (σ a)))
  have valid (a) := pin_ne i (u a) (proj i (σ a)) ⟨σ a, mem_filter.mpr ⟨hσ a,rfl⟩⟩
  have mix (v) (hv : good v) : marginalMass (k.trans sdiff_subset) v =
      step K (marginalMass j v) := by
    apply mixture v i k j
    intro r hr
    let a := proj j r
    suffices pin (u a) (proj i (σ a)) = pin v (proj i r) by
      exact congrArg (marginalMass k) this
    funext z
    by_cases hz : z.val ∈ P
    · unfold pin
      rw [dite_eq_left hz, dite_eq_left hz]
      exact congrFun (eq a v r hv hr rfl) ⟨_, rim z hz⟩
    exact same _ _ (hu a) hv _ _ z hz
  change tv (marginalMass (k.trans sdiff_subset) s) (marginalMass (k.trans sdiff_subset) t) ≤ _
  rw [mix s (Or.inl rfl), mix t (Or.inr rfl)]
  exact contract_general K _ _ (by rw [marginalMass_sum j s hs, marginalMass_sum j t ht])
    (fun a b => later _ _ (valid a) (valid b) (same _ _ (hu a) (hu b) _ _))

/-- A finite-volume weak spatial mixing estimate. -/
def WeakMix (C c : ℝ) : Prop :=
  ∀ {V A : Finset Vertex} (h : A ⊆ V) (s t : Coloring (exterior V)),
    (extensions s).Nonempty → (extensions t).Nonempty →
    ∀ r : ℕ, (∀ x ∈ A, ∀ z : exterior V, r ≤ latticeDistance x z.val) →
    marginalTV h s t ≤ C * (A.card : ℝ) * Real.exp (-c * r)

def level (L : Finset Vertex) (f : Vertex → ℕ) (a : ℕ) := L.filter (fun x => f x = a)

/-- The coordinate may run outward from a defect or inward toward an observation. -/
theorem sweep {C c q : ℝ} (weak : WeakMix C c) (hc : 0 ≤ C) (hq : 0 ≤ q)
    (f : Vertex → ℕ) (lip : ∀ x z, f x ≤ f z + latticeDistance x z)
    (r : ℕ) (hr : 0 < r) (n a : ℕ)
    (h : U ⊆ L) (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty)
    (front : ∀ z : exterior L, a ≤ f z.val → s z = t z)
    (far : ∀ x ∈ U, a + 2*r*n ≤ f x)
    (take : ℕ → ℕ) (bits : ∀ i, take i = 0 ∨ take i = 1)
    (clear : ∀ i < n, take i = 1 → ∀ z : exterior L,
       f z.val < a + 2*r*i ∨ a + 2*r*i + 2*r ≤ f z.val)
    (cost : ∀ i < n, take i = 1 →
       C * ((level L f (a+2*r*i+r)).card : ℝ) * Real.exp (-c * r) ≤ q) :
    marginalTV h s t ≤ q ^ (∑ i ∈ range n, take i) := by
  induction n generalizing L a take with
  | zero => simpa using marginalTV_le_one h s t hs ht
  | succ n ih =>
    simp only [Nat.mul_succ] at far
    let T := level L f (a+r)
    let P := L.filter (fun x => f x ≤ a+r)
    have iP : P ⊆ L := filter_subset ..
    have j : T ⊆ L := filter_subset ..
    have k : U ⊆ L \ P := by
      intro x hx
      exact mem_sdiff.mpr ⟨h hx, fun hp => by
        have := (mem_filter.mp hp).2
        have := far x hx
        omega⟩
    have outside (z : exterior (L \ P)) : a+r ≤ f z.val := by
      obtain ⟨_,x,hx,e⟩ := z.property
      obtain ⟨hl,hp⟩ := mem_sdiff.mp hx
      have gt : ¬ f x ≤ a+r := fun le => hp (mem_filter.mpr ⟨hl,le⟩)
      have := lip x z.val
      omega
    have rim (z : exterior (L \ P)) (hz : z.val ∈ P) : z.val ∈ T :=
      mem_filter.mpr ⟨iP hz, le_antisymm (mem_filter.mp hz).2 (outside z)⟩
    have common (z : exterior L) (hz : z.val ∈ exterior (L \ P)) : s z = t z :=
      front z (by have e : a+r ≤ f z.val := outside ⟨_,hz⟩; omega)
    let D := q ^ (∑ i ∈ range n, take (i+1))
    have later (u v : Coloring (exterior (L \ P))) (hu : (extensions u).Nonempty)
        (hv : (extensions v).Nonempty) (he : ∀ z : exterior (L \ P), z.val ∉ P → u z = v z) :
        marginalTV k u v ≤ D := by
      refine ih (a+2*r) k u v hu hv ?_ ?_ (fun i => take (i+1)) (fun i => bits _) ?_ ?_
      · intro z hz
        exact he z (fun hp => by have := (mem_filter.mp hp).2; omega)
      · intro x hx
        have := far x hx
        omega
      · intro i hi e z
        by_cases hz : z.val ∈ P
        · left
          have := (mem_filter.mp hz).2
          omega
        have old : z.val ∈ exterior L := by
          obtain ⟨out,x,hx,adj⟩ := z.property
          exact ⟨fun hin => out (mem_sdiff.mpr ⟨hin,hz⟩),x,(mem_sdiff.mp hx).1,adj⟩
        have u := clear (i+1) (by omega) e ⟨_,old⟩
        simp only [Nat.mul_succ] at u
        omega
      · intro i hi e
        have sub : level (L \ P) f (a+2*r+2*r*i+r) ⊆ level L f (a+2*r*(i+1)+r) := by
          intro x hx
          obtain ⟨h1,h2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(mem_sdiff.mp h1).1,by rw [Nat.mul_succ]; omega⟩
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card sub)) hc) (Real.exp_pos _).le) (cost _ (by omega) e)
    have first : marginalTV j s t ≤ q ^ take 0 := by
      rcases bits 0 with e | e
      · rw [e,pow_zero]
        exact marginalTV_le_one j s t hs ht
      rw [e,pow_one]
      have bd := cost 0 (by omega) e
      simp only [mul_zero,add_zero] at bd
      refine (weak j s t hs ht r ?_).trans bd
      intro x hx z
      have h1 := (mem_filter.mp hx).2
      have h2 := clear 0 (by omega) e z
      simp only [mul_zero,add_zero] at h2
      have h3 := lip x z.val
      have h4 := lip z.val x
      unfold latticeDistance at *
      omega
    rw [sum_range_succ',pow_add]
    exact (rim_cut s t hs iP k j rim common D later ht).trans
      (mul_le_mul_of_nonneg_left first (pow_nonneg hq _))

end PC000657.Strip
#print axioms PC000657.Strip.sweep
