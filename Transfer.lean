module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace PC000657.Transfer
open Finset

/-- The number of proper vertical pairs from two lists of allowed colors. -/
def pairs (A B : Finset (Fin 5)) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 ≠ p.2).card

lemma pairs_card (A B : Finset (Fin 5)) :
    pairs A B + (A ∩ B).card = A.card * B.card := by
  have diag : ((A ×ˢ B).filter fun p => ¬ p.1 ≠ p.2).card = (A ∩ B).card := by
    apply card_bij (fun p _ => p.1)
    · rintro ⟨a,b⟩ h
      simp at h
      exact mem_inter.mpr ⟨h.1.1, h.2.symm ▸ h.1.2⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
      simp at h h' e
      exact Prod.ext e (h.2.symm.trans (e.trans h'.2))
    · intro a ha
      exact ⟨(a,a), by simpa using ha, rfl⟩
  unfold pairs
  rw [← diag, card_filter_add_card_filter_not, card_product]

/-- After the common restrictions, each row has at least three colors.
Each incoming state removes at most one color per row. -/
structure Allowed (A B X Y : Finset (Fin 5)) : Prop where
  top : X ⊆ A
  bottom : Y ⊆ B
  top_size : 3 ≤ A.card
  bottom_size : 3 ≤ B.card
  top_loss : A.card ≤ X.card + 1
  bottom_loss : B.card ≤ Y.card + 1

variable {A B X Y Z T : Finset (Fin 5)}

lemma count_positive (h : Allowed A B X Y) : 2 ≤ pairs X Y := by
  have hx : 2 ≤ X.card := by have := h.top_size; have := h.top_loss; omega
  have hy : 2 ≤ Y.card := by have := h.bottom_size; have := h.bottom_loss; omega
  have e := pairs_card X Y
  have hi : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
  have := Nat.mul_le_mul_left X.card hy
  omega

lemma ratio (h : Allowed A B X Y) (k : Allowed A B Z T) :
    2 * pairs X Y ≤ 7 * pairs Z T := by
  have hsub : pairs X Y ≤ pairs A B := by
    apply card_le_card
    intro p hp
    obtain ⟨hp, ne⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mk_mem_product (h.top (mem_product.mp hp).1)
      (h.bottom (mem_product.mp hp).2), ne⟩
  have hz : 2 ≤ Z.card := by have := k.top_size; have := k.top_loss; omega
  have ht : 2 ≤ T.card := by have := k.bottom_size; have := k.bottom_loss; omega
  have hi : (Z ∩ T).card ≤ (A ∩ B).card := card_le_card (inter_subset_inter k.top k.bottom)
  have iz : (Z ∩ T).card ≤ Z.card := card_le_card inter_subset_left
  have it : (Z ∩ T).card ≤ T.card := card_le_card inter_subset_right
  have m := Nat.mul_le_mul k.top_loss k.bottom_loss
  have p := Nat.mul_le_mul_left Z.card ht
  have q := Nat.mul_le_mul_right T.card hz
  nlinarith only [pairs_card A B, pairs_card Z T, hsub, hi, iz, it, m, p, q, hz, ht]

/-- An extremizer with both caps 0 and the two endpoint words 12 and 21. -/
theorem sharp_counts :
    pairs {2,3,4} {1,3,4} = 7 ∧ pairs {3,4} {3,4} = 2 := by decide +kernel

variable {ι : Type} [Fintype ι]

/-- A finite likelihood ratio bound, allowing zeros in both rows. -/
theorem ratios (f g : ι → ℝ) (hf : 0 < ∑ i, f i) (hg : 0 < ∑ i, g i)
    {r : ℝ} (hr : 1 < r) (a : ∀ i, f i ≤ r * g i) (b : ∀ i, g i ≤ r * f i) :
    (1/2 : ℝ) * ∑ i, |f i / (∑ j, f j) - g i / (∑ j, g j)| ≤ (r-1)/(r+1) := by
  let F := ∑ i, f i
  let G := ∑ i, g i
  have u : F ≤ r * G := by unfold F G; rw [mul_sum]; exact sum_le_sum fun i _ => a i
  have v : G ≤ r * F := by unfold F G; rw [mul_sum]; exact sum_le_sum fun i _ => b i
  have pos : 0 < (r-1)*(r+1) := mul_pos (by linarith) (by linarith)
  have point (i : ι) : (r-1)*(r+1) * |f i * G - F * g i| ≤
      (r * G - F) * (r * f i - g i) + (r * F - G) * (r * g i - f i) := by
    rw [← abs_of_pos pos, ← abs_mul, abs_le]
    constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (b i)),
      mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr (a i))]
  have total := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum] at total
  have fg : 0 < F * G := mul_pos hf hg
  change (1/2 : ℝ) * ∑ i, |f i / F - g i / G| ≤ _
  simp only [div_sub_div _ _ (show F ≠ 0 from hf.ne') (show G ≠ 0 from hg.ne'), abs_div,
    abs_of_pos fg, ← sum_div]
  rw [← mul_div_assoc, div_le_div_iff₀ fg (show 0 < r+1 by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < r-1 by linarith)
  linarith only [total, mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg (F - G))]

/-- Common zero weights are permitted. No division by individual entries. -/
theorem normalized_tv (f g : ι → ℝ) (hf : 0 < ∑ i, f i) (hg : 0 < ∑ i, g i)
    (r : ∀ i, 2 * f i ≤ 7 * g i) (s : ∀ i, 2 * g i ≤ 7 * f i) :
    (1/2 : ℝ) * ∑ i, |f i / (∑ j, f j) - g i / (∑ j, g j)| ≤ 5/9 := by
  have e := ratios f g hf hg (show (1:ℝ) < 7/2 by norm_num)
    (fun i => by linarith only [r i]) (fun i => by linarith only [s i])
  exact e.trans (by norm_num)

noncomputable def weight (X Y : ι → Finset (Fin 5)) (w : ι → ℝ) (i : ι) : ℝ :=
  pairs (X i) (Y i) * w i

lemma weight_pos {A B X Y : ι → Finset (Fin 5)} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∃ i, 0 < w i)
    (h : ∀ i, Allowed (A i) (B i) (X i) (Y i)) : 0 < ∑ i, weight X Y w i := by
  obtain ⟨i, hi⟩ := hn
  apply sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j))
  exact ⟨i, mem_univ i, mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (count_positive (h i)))) hi⟩

omit [Fintype ι] in
lemma weight_ratio {A B X Y Z T : ι → Finset (Fin 5)} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, Allowed (A i) (B i) (X i) (Y i))
    (k : ∀ i, Allowed (A i) (B i) (Z i) (T i)) (i : ι) :
    2 * weight X Y w i ≤ 7 * weight Z T w i := by
  unfold weight
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  exact_mod_cast ratio (h i) (k i)

theorem twoRowTransfer {A B X Y Z T : ι → Finset (Fin 5)} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∃ i, 0 < w i)
    (h : ∀ i, Allowed (A i) (B i) (X i) (Y i))
    (k : ∀ i, Allowed (A i) (B i) (Z i) (T i)) :
    (1/2 : ℝ) * ∑ i, |weight X Y w i / (∑ j, weight X Y w j) -
      weight Z T w i / (∑ j, weight Z T w j)| ≤ 5/9 :=
  normalized_tv _ _ (weight_pos w hw hn h) (weight_pos w hw hn k)
    (weight_ratio w hw h k) (weight_ratio w hw k h)

/-- Dobrushin contraction via a maximizing sign function and centering. -/
noncomputable def tv (p q : ι → ℝ) : ℝ := (1/2 : ℝ) * ∑ i, |p i - q i|

variable {κ : Type} [Fintype κ]

omit [Fintype κ] in
noncomputable def step (K : ι → κ → ℝ) (p : ι → ℝ) (j : κ) := ∑ i, p i * K i j

lemma contract_general [Nonempty ι] {D : ℝ} (K : ι → κ → ℝ) (p q : ι → ℝ)
    (mass : ∑ i, p i = ∑ i, q i) (bound : ∀ i k, tv (K i) (K k) ≤ D) :
    tv (step K p) (step K q) ≤ D * tv p q := by
  let sign (j : κ) : ℝ := if step K q j ≤ step K p j then 1 else -1
  let a (i : ι) := ∑ j, K i j * sign j
  obtain ⟨m, _, hm⟩ := exists_max_image univ a univ_nonempty
  have centered (i : ι) : |a i - (a m - D)| ≤ D := by
    have h : a m - a i ≤ ∑ j, |K m j - K i j| := by
      unfold a
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      rw [← sub_mul]
      unfold sign
      split
      · rw [mul_one]; exact le_abs_self _
      · rw [mul_neg_one]; exact neg_le_abs _
    have hb := bound m i
    unfold tv at hb
    rw [abs_le]
    constructor <;> linarith [hm i (mem_univ _)]
  have ident : ∑ j, |step K p j - step K q j| =
      ∑ i, (p i - q i) * (a i - (a m - D)) := by
    calc
      _ = ∑ j, (step K p j - step K q j) * sign j := by
        apply sum_congr rfl
        intro j _
        unfold sign
        split
        · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h), mul_one]
        · rename_i h; rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), mul_neg_one]
      _ = ∑ i, (p i - q i) * a i := by
        simp only [step, ← sum_sub_distrib, ← sub_mul, sum_mul]
        rw [sum_comm]
        simp only [a, mul_sum, mul_assoc]
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass, sub_self, zero_mul, sub_zero]
  have est : ∑ i, (p i - q i) * (a i - (a m - D)) ≤
      ∑ i, |p i - q i| * (D) := by
    apply sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (centered i) (abs_nonneg _)
  rw [← sum_mul] at est
  unfold tv
  rw [ident]
  linarith

lemma contract [Nonempty ι] (K : ι → ι → ℝ) (p q : ι → ℝ)
    (mass : ∑ i, p i = ∑ i, q i) (bound : ∀ i k, tv (K i) (K k) ≤ 5/9) :
    tv (step K p) (step K q) ≤ 5/9 * tv p q := by
  exact contract_general K p q mass bound

/-- Each output has common lists and a suffix weight. The input changes
only the two lists by removing at most one color from each. -/
structure Bridge (ι : Type) where
  A : ι → Finset (Fin 5)
  B : ι → Finset (Fin 5)
  X : ι → ι → Finset (Fin 5)
  Y : ι → ι → Finset (Fin 5)
  w : ι → ℝ
  nonneg : ∀ j, 0 ≤ w j
  pos : ∃ j, 0 < w j
  legal : ∀ i j, Allowed (A j) (B j) (X i j) (Y i j)

noncomputable def Bridge.kernel (b : Bridge ι) (i j : ι) :=
  weight (b.X i) (b.Y i) b.w j / ∑ z, weight (b.X i) (b.Y i) b.w z

lemma Bridge.preserve (b : Bridge ι) (p : ι → ℝ) :
    ∑ j, step b.kernel p j = ∑ i, p i := by
  unfold step
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold Bridge.kernel
  rw [← mul_sum, ← sum_div, div_self (weight_pos b.w b.nonneg b.pos (b.legal i)).ne', mul_one]

noncomputable def evolve (p : ι → ℝ) : List (Bridge ι) → ι → ℝ
  | [] => p
  | b :: bs => evolve (step b.kernel p) bs

theorem chain_contraction (bs : List (Bridge ι)) (p q : ι → ℝ)
    (mass : ∑ i, p i = ∑ i, q i) :
    tv (evolve p bs) (evolve q bs) ≤ (5/9 : ℝ)^bs.length * tv p q := by
  induction bs generalizing p q with
  | nil => simp [evolve]
  | cons b bs ih =>
    have : Nonempty ι := ⟨b.pos.choose⟩
    have h := contract b.kernel p q mass
      (fun i k => twoRowTransfer b.w b.nonneg b.pos (b.legal i) (b.legal k))
    have e := ih (step b.kernel p) (step b.kernel q) (by rw [b.preserve, b.preserve, mass])
    simp only [evolve, List.length_cons, pow_succ, mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) _))

/-- Caps 0, endpoint states 12 and 21, unit weights and no other outputs. -/
def extremal : Bridge Bool where
  A j := if j then {2,3,4} else {1,3,4}
  B j := if j then {1,3,4} else {2,3,4}
  X i j := if i = j then (if j then {2,3,4} else {1,3,4}) else {3,4}
  Y i j := if i = j then (if j then {1,3,4} else {2,3,4}) else {3,4}
  w _ := 1
  nonneg _ := zero_le_one
  pos := ⟨true, one_pos⟩
  legal := by intro i j; cases i <;> cases j <;> constructor <;> decide +kernel

lemma extremal_kernel (i j : Bool) :
    extremal.kernel i j = if i = j then 7/9 else 2/9 := by
  have e : pairs {1,3,4} {2,3,4} = 7 := by decide +kernel
  cases i <;> cases j <;>
    norm_num [Bridge.kernel, Fintype.sum_bool, weight, extremal,
      sharp_counts.1, sharp_counts.2, e]

lemma extremal_step (p q : Bool → ℝ) (h : ∑ i, p i = ∑ i, q i) :
    tv (step extremal.kernel p) (step extremal.kernel q) = 5/9 * tv p q := by
  have eq (i : Bool) : step extremal.kernel p i - step extremal.kernel q i =
      (5/9 : ℝ) * (p i - q i) := by
    rw [Fintype.sum_bool, Fintype.sum_bool] at h
    cases i <;> simp [step, extremal_kernel] <;> linarith
  unfold tv
  simp only [eq, abs_mul, abs_of_pos (show (0:ℝ) < 5/9 by norm_num), ← mul_sum]
  ring

theorem sharp_chain (n : ℕ) (p q : Bool → ℝ) (h : ∑ i, p i = ∑ i, q i) :
    tv (evolve p (List.replicate n extremal)) (evolve q (List.replicate n extremal)) =
      (5/9 : ℝ)^n * tv p q := by
  induction n generalizing p q with
  | zero => simp [evolve]
  | succ n ih =>
    rw [List.replicate_succ, evolve, evolve, ih _ _ (by rw [Bridge.preserve, Bridge.preserve, h]),
      extremal_step _ _ h, pow_succ, mul_assoc]

end PC000657.Transfer

#print axioms PC000657.Transfer.chain_contraction
#print axioms PC000657.Transfer.sharp_chain
