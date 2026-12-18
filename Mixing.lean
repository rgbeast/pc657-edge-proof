module
public import Repair
public import Transfer
@[expose] public section

namespace PC000657.Strip
open Finset Transfer
variable {L S P U : Finset Vertex}

lemma counts (h : U ⊆ L) (s : Coloring (exterior L)) :
    ∑ η, ((fiber h s η).card : ℝ) = (extensions s).card := by
  simp only [← Nat.cast_sum, fiber, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true]

lemma shield_tv (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (sub : S ⊆ L) (sh : Shield s t S)
    {w : ℕ} (hw : 0 < w) (size : S.card ≤ w) :
    marginalTV (sdiff_subset : L \ S ⊆ L) s t ≤ ((5:ℝ)^w-1)/(5^w+1) := by
  let h : L \ S ⊆ L := sdiff_subset
  have cmp (p q : Coloring (exterior L)) (hq : (extensions q).Nonempty)
      (hh : Shield p q S) (η : Coloring (L \ S : Finset Vertex)) :
      ((fiber h p η).card : ℝ) ≤ (5:ℝ)^w * (fiber h q η).card := by
    exact_mod_cast (fiber_bound p q hq S sub hh η).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 5) size))
  have gt : 1 < (5:ℝ)^w := one_lt_pow₀ (by norm_num) hw.ne'
  have e := ratios (fun η => ((fiber h s η).card : ℝ)) (fun η => ((fiber h t η).card : ℝ))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr hs))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr ht))
    gt (cmp s t ht sh) (cmp t s hs (fun x y d n => (sh x y d n).symm))
  rw [counts, counts] at e
  exact e

lemma mixture (s : Coloring (exterior L)) (i : P ⊆ L) (k : U ⊆ L \ P)
    (j : S ⊆ L) (K : Coloring S → Coloring U → ℝ)
    (agree : ∀ σ ∈ extensions s, K (proj j σ) = marginalMass k (pin s (proj i σ))) :
    marginalMass (k.trans sdiff_subset) s = step K (marginalMass j s) := by
  classical
  funext a
  let h : U ⊆ L := k.trans sdiff_subset
  have per (η : Coloring P) :
      ∑ σ ∈ fiber i s η, K (proj j σ) a =
      (((fiber i s η).filter (fun σ => proj h σ = a)).card : ℝ) := by
    by_cases hn : (fiber i s η).Nonempty
    · have card := fiber_card i s η hn (fun _ => True)
      simp only [filter_true] at card
      have e : ∑ σ ∈ fiber i s η, K (proj j σ) a =
          ∑ _σ ∈ fiber i s η, marginalMass k (pin s η) a := by
        apply sum_congr rfl
        intro σ hσ
        obtain ⟨hs,he⟩ := mem_filter.mp hσ
        rw [agree σ hs, he]
      rw [e, sum_const, nsmul_eq_mul, card, mass_eq, mul_div_cancel₀ _
        (Nat.cast_ne_zero.mpr (card_pos.mpr (pin_ne i s η hn)).ne')]
      exact congrArg Nat.cast (fiber_card i s η hn (fun r => proj k r = a)).symm
    simp [not_nonempty_iff_eq_empty.mp hn]
  have sum : ∑ σ ∈ extensions s, K (proj j σ) a = ((fiber h s a).card : ℝ) := by
    rw [← sum_fiberwise (extensions s) (proj i)]
    change ∑ η, ∑ σ ∈ fiber i s η, K (proj j σ) a = _
    simp_rw [per]
    rw [← Nat.cast_sum]
    have swap (η : Coloring P) : (fiber i s η).filter (fun σ => proj h σ = a) =
        (fiber h s a).filter (fun σ => proj i σ = η) := by
      ext σ
      simp only [fiber, mem_filter]
      exact and_right_comm
    simp_rw [swap]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← sum_fiberwise (extensions s) (proj j)] at sum
  have row (z : Coloring S) :
      ∑ σ ∈ fiber j s z, K (proj j σ) a = ((fiber j s z).card : ℝ) * K z a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
  change ∑ z, ∑ σ ∈ fiber j s z, K (proj j σ) a = _ at sum
  simp_rw [row] at sum
  unfold step
  simp only [mass_eq, div_mul_eq_mul_div, ← sum_div, sum]

/-- Delete a prefix P. Only its exposed rim can affect the remaining region.
S is any subset of the deleted part hidden from the remainder. -/
theorem cut (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (i : P ⊆ L) (k : U ⊆ L \ P) (S : Finset Vertex)
    (hidden : ∀ z : exterior (L \ P), z.val ∉ S)
    (common : ∀ z : exterior L, z.val ∈ exterior (L \ P) → s z = t z)
    (D : ℝ)
    (later : ∀ (u v : Coloring (exterior (L \ P))), (extensions u).Nonempty →
      (extensions v).Nonempty → (∀ z : exterior (L \ P), z.val ∉ P → u z = v z) →
      marginalTV k u v ≤ D)
    (ht : (extensions t).Nonempty) :
    marginalTV (k.trans sdiff_subset) s t ≤ D * marginalTV (sdiff_subset : L \ S ⊆ L) s t := by
  classical
  let j : L \ S ⊆ L := sdiff_subset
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
  have pick (a : Coloring (L \ S : Finset Vertex)) :
      ∃ u σ, good u ∧ σ ∈ extensions u ∧
        (∀ v r, good v → r ∈ extensions v → proj j r = a → proj j σ = a) := by
    by_cases h : ∃ v r, good v ∧ r ∈ extensions v ∧ proj j r = a
    · obtain ⟨v,r,hv,hr,e⟩ := h
      exact ⟨v,r,hv,hr,fun _ _ _ _ _ => e⟩
    obtain ⟨r,hr⟩ := hs
    exact ⟨s,r,Or.inl rfl,hr,fun v σ hv hσ e => (h ⟨v,σ,hv,hσ,e⟩).elim⟩
  choose u σ hu hσ eq using pick
  let K (a : Coloring (L \ S : Finset Vertex)) := marginalMass k (pin (u a) (proj i (σ a)))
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
      exact congrFun (eq a v r hv hr rfl) ⟨_, mem_sdiff.mpr ⟨i hz, hidden z⟩⟩
    exact same _ _ (hu a) hv _ _ z hz
  change tv (marginalMass (k.trans sdiff_subset) s) (marginalMass (k.trans sdiff_subset) t) ≤ _
  rw [mix s (Or.inl rfl), mix t (Or.inr rfl)]
  exact contract_general K _ _ (by rw [marginalMass_sum j s hs, marginalMass_sum j t ht])
    (fun a b => later _ _ (valid a) (valid b) (same _ _ (hu a) (hu b) _ _))

end PC000657.Strip
