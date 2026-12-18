module
public import Mixing

@[expose] public section
namespace PC000657.Strip
open Finset

noncomputable def rate (w : ℕ) : ℝ := ((5:ℝ)^w-1)/(5^w+1)

lemma rate_pos {w : ℕ} (hw : 0 < w) : 0 < rate w := by
  have gt : 1 < (5:ℝ)^w := one_lt_pow₀ (by norm_num) hw.ne'
  exact div_pos (by linarith) (by linarith)

def layer (L : Finset Vertex) (y : Vertex) (a : ℕ) :=
  L.filter (fun x => latticeDistance y x = a)

lemma lip {x z : Vertex} (y : Vertex) (h : latticeDistance x z = 1) :
    latticeDistance y x ≤ latticeDistance y z + 1 := by
  unfold latticeDistance at *
  omega

/-- Only the selected odd layers pay a contraction factor. -/
lemma peel (n : ℕ) {w : ℕ} (hw : 0 < w) (y : Vertex) (L U : Finset Vertex)
    (h : U ⊆ L) (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (a : ℕ)
    (start : ∀ x ∈ L, a ≤ latticeDistance y x)
    (front : ∀ z : exterior L, a ≤ latticeDistance y z.val → s z = t z)
    (far : ∀ x ∈ U, a + 2*n ≤ latticeDistance y x)
    (take : ℕ → ℕ) (bits : ∀ i, take i = 0 ∨ take i = 1)
    (width : ∀ i < n, take i = 1 → (layer L y (a+2*i)).card ≤ w) :
    marginalTV h s t ≤ rate w ^ (∑ i ∈ range n, take i) := by
  induction n generalizing L s t a take with
  | zero => simpa using marginalTV_le_one h s t hs ht
  | succ n ih =>
    let S := layer L y a
    let P := L.filter (fun x => latticeDistance y x < a+2)
    have iP : P ⊆ L := filter_subset ..
    have k : U ⊆ L \ P := by
      intro x hx
      have := far x hx
      exact mem_sdiff.mpr ⟨h hx, fun hp => by have := (mem_filter.mp hp).2; omega⟩
    have next (x) (hx : x ∈ L \ P) : a+2 ≤ latticeDistance y x := by
      obtain ⟨hl,hp⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun e => hp (mem_filter.mpr ⟨hl,e⟩)
    have outside (z) (hz : z ∈ exterior (L \ P)) : a+1 ≤ latticeDistance y z := by
      obtain ⟨_,x,hx,he⟩ := hz
      have := next x hx
      have := lip y he
      omega
    have hidden (z : exterior (L \ P)) : z.val ∉ S := by
      intro he
      have := (mem_filter.mp he).2
      have := outside _ z.property
      omega
    have common (z : exterior L) (hz : z.val ∈ exterior (L \ P)) : s z = t z :=
      front z (by have := outside _ hz; omega)
    let D := rate w ^ (∑ i ∈ range n, take (i+1))
    have later (u v : Coloring (exterior (L \ P))) (hu : (extensions u).Nonempty)
        (hv : (extensions v).Nonempty) (he : ∀ z : exterior (L \ P), z.val ∉ P → u z = v z) :
        marginalTV k u v ≤ D := by
      apply ih _ k u v hu hv (a+2) next _ _ (fun i => take (i+1)) (fun i => bits (i+1))
      · intro j hj hj'
        have le : layer (L \ P) y (a+2+2*j) ⊆ layer L y (a+2*(j+1)) := by
          intro x hx
          obtain ⟨hl,hd⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(mem_sdiff.mp hl).1, by omega⟩
        exact (card_le_card le).trans (width _ (by omega) hj')
      · intro z hz
        exact he z (fun hp => by have := (mem_filter.mp hp).2; omega)
      · intro x hx
        have := far x hx
        omega
    have cost : marginalTV (sdiff_subset : L \ S ⊆ L) s t ≤ rate w ^ take 0 := by
      rcases bits 0 with e | e
      · rw [e, pow_zero]; exact marginalTV_le_one _ _ _ hs ht
      rw [e, pow_one]
      have sh : Shield s t S := by
        intro x z hx hS
        have := start x.val x.property
        have ne : latticeDistance y x.val ≠ a := fun h' => hS (mem_filter.mpr ⟨x.property,h'⟩)
        have := lip y hx
        exact front z (by omega)
      exact shield_tv s t hs ht (filter_subset ..) sh hw (by simpa [layer] using width 0 (by omega) e)
    rw [sum_range_succ', pow_add]
    exact (cut s t hs iP k S hidden common D later ht).trans
      (mul_le_mul_of_nonneg_left cost (pow_nonneg (rate_pos hw).le _))

variable {L U : Finset Vertex} {w : ℕ}

/-- Explicit scale for the exponential bounds below. -/
noncomputable def speed (w : ℕ) : ℝ := 1 / ((5:ℝ)^w + 1)

lemma speed_pos (w : ℕ) : 0 < speed w :=
  one_div_pos.mpr (add_pos (pow_pos (by norm_num) _) one_pos)

lemma geometric (hw : 0 < w) (n d : ℕ) (hd : d ≤ 2*n+2) :
    rate w ^ n ≤ Real.exp (2*speed w) * Real.exp (-speed w * d) := by
  have e : rate w ≤ Real.exp (-2 * speed w) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold rate speed
    have pos : 0 < (5:ℝ)^w + 1 := add_pos (pow_pos (by norm_num) _) one_pos
    field_simp
    linarith
  apply (pow_le_pow_left₀ (rate_pos hw).le e n).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have ed : (d:ℝ) ≤ 2*(n:ℝ)+2 := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_left ed (speed_pos w).le]

lemma via_layers (hw : 0 < w) (h : U ⊆ L) (hu : U.Nonempty)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val)
    (take : ℕ → ℕ) (bits : ∀ i, take i = 0 ∨ take i = 1)
    (width : ∀ i < (distanceTo y.val hu - 1)/2, take i = 1 →
      (layer L y.val (1+2*i)).card ≤ w) :
    marginalTV h s t ≤ rate w ^ (∑ i ∈ range ((distanceTo y.val hu - 1)/2), take i) := by
  have start (x : Vertex) (hx : x ∈ L) : 1 ≤ latticeDistance y.val x := by
    have ne : y.val ≠ x := fun e => y.property.1 (e.symm ▸ hx)
    rw [Ne, Prod.ext_iff] at ne
    unfold latticeDistance
    omega
  apply peel _ hw y.val L U h s t hs ht 1 start _ _ take bits width
  · intro z hz
    exact ha z (fun e => by simp [e, latticeDistance] at hz)
  · intro x hx
    have e : distanceTo y.val hu ≤ latticeDistance y.val x :=
      min'_le _ _ (mem_image_of_mem _ hx)
    have := start x (h hx)
    omega

lemma layer_rows (y : Vertex) (a : ℕ) :
    (layer L y a).card ≤ 2 * (L.image Prod.snd).card := by
  let f (x : Vertex) := (x.2, decide (x.1 ≤ y.1))
  have inj : Set.InjOn f ↑(layer L y a) := by
    rintro ⟨b,c⟩ hx ⟨d,e⟩ hz eq
    have he := (mem_filter.mp hx).2
    have hd := (mem_filter.mp hz).2
    simp only [f, Prod.mk.injEq, decide_eq_decide] at eq
    simp only [latticeDistance] at he hd
    simp only [Prod.mk.injEq]
    omega
  have sub : (layer L y a).image f ⊆ L.image Prod.snd ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mk_mem_product (mem_image_of_mem _ (mem_filter.mp hx).1) (mem_univ _)
  rw [← card_image_of_injOn inj]
  simpa [card_product, mul_comm] using card_le_card sub

/-- Joint SSM on arbitrary finite subsets of at most w horizontal rows.
The prefactor does not grow with the size of the observation. -/
theorem strip_ssm (hw : 0 < w) (rows : (L.image Prod.snd).card ≤ w)
    (h : U ⊆ L) (hu : U.Nonempty) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ Real.exp (2*speed (2*w)) *
      Real.exp (-speed (2*w) * (distanceTo y.val hu : ℝ)) := by
  have pos : 0 < 2*w := by omega
  refine (via_layers pos h hu s t hs ht y ha (fun _ => 1) (fun _ => Or.inr rfl)
    (fun i _ _ => (layer_rows ..).trans (Nat.mul_le_mul_left 2 rows))).trans ?_
  apply geometric pos
  simp
  omega

/-- A thin layer is useful even if its neighbors have unbounded width. -/
def thin (L : Finset Vertex) (y : Vertex) (w i : ℕ) : ℕ :=
  if (layer L y (1+2*i)).card ≤ w then 1 else 0

def thinCount (L : Finset Vertex) (y : Vertex) (w n : ℕ) : ℕ :=
  ∑ i ∈ range n, thin L y w i

theorem sparse_layers (hw : 0 < w) (h : U ⊆ L) (hu : U.Nonempty)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ rate w ^ thinCount L y.val w ((distanceTo y.val hu - 1)/2) := by
  apply via_layers hw h hu s t hs ht y ha (thin L y.val w)
  · intro i; unfold thin; split <;> simp
  · intro i _ e
    simpa [thin] using e

def ball (L : Finset Vertex) (y : Vertex) (r : ℕ) :=
  L.filter (fun x => latticeDistance y x < r)

lemma odd_count (L : Finset Vertex) (y : Vertex) (n : ℕ) :
    ∑ i ∈ range n, (layer L y (1+2*i)).card ≤ (ball L y (2*n)).card := by
  let g (x : Vertex) := latticeDistance y x / 2
  have le (i : ℕ) : layer L y (1+2*i) ⊆ L.filter (fun x => g x = i) := by
    intro x hx
    obtain ⟨hl,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hl, by unfold g; omega⟩
  refine (sum_le_sum (s := range n) (fun i _ => card_le_card (le i))).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro x hx
  obtain ⟨hl,hd⟩ := mem_filter.mp hx
  rw [mem_range] at hd
  unfold g at hd
  exact mem_filter.mpr ⟨hl,by omega⟩

lemma many_thin (L : Finset Vertex) (y : Vertex) (n : ℕ) (hw : 0 < w)
    (size : (ball L y (2*n)).card ≤ w * (2*n)) :
    n ≤ 2 * thinCount L y (4*w) n := by
  have pt (i : ℕ) : 4*w ≤ (layer L y (1+2*i)).card + 4*w * thin L y (4*w) i := by
    unfold thin
    split <;> simp; omega
  have total := sum_le_sum (s := range n) (fun i _ => pt i)
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum] at total
  apply le_of_mul_le_mul_left _ hw
  unfold thinCount
  linarith only [total, (odd_count L y n).trans size]

/-- Linear volume is needed only at one radius. No condition beyond that ball. -/
theorem linear_volume_ssm (hw : 0 < w) (h : U ⊆ L) (hu : U.Nonempty)
    (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val)
    (size : let r := 2*((distanceTo y.val hu - 1)/2)
            (ball L y.val r).card ≤ w * r) :
    marginalTV h s t ≤ Real.exp (2*speed (4*w)) *
      Real.exp (-(speed (4*w)/2) * (distanceTo y.val hu : ℝ)) := by
  let d := distanceTo y.val hu
  let n := (d-1)/2
  have pos : 0 < 4*w := by omega
  have count := many_thin L y.val n hw size
  refine (sparse_layers pos h hu s t hs ht y ha).trans ?_
  refine (geometric pos (thinCount L y.val (4*w) n) (n+1) (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  have le : (d:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast (show d ≤ 2*(n+1) by omega)
  rw [Nat.cast_add, Nat.cast_one]
  change -speed (4*w) * ((n:ℝ)+1) ≤ -(speed (4*w)/2) * (d:ℝ)
  linarith only [mul_le_mul_of_nonneg_left le (speed_pos (4*w)).le]

end PC000657.Strip

#print axioms PC000657.Strip.strip_ssm
#print axioms PC000657.Strip.sparse_layers
#print axioms PC000657.Strip.linear_volume_ssm
