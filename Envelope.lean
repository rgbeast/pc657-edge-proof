module
public import Balance
@[expose] public section
namespace PC000657.Envelope
open Finset
variable {I X : Type} [Fintype I] [Fintype X]

/-- Symmetric coefficient test. The diagonal pays for all positive
off-diagonal entries in the same row. -/
theorem quadratic [DecidableEq I] (A : I → I → ℝ) (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, (if j = i then A i j else max (A i j) 0) ≤ 0)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ∑ j, w i * w j * A i j ≤ 0 := by
  classical
  let B (i j : I) := if j = i then A i j else max (A i j) 0
  have bs (i j) : B i j = B j i := by
    by_cases e : j = i
    · subst j; rfl
    simp [B,e,Ne.symm e,sym i j]
  have one : ∑ i, ∑ j, (w i)^2 * B i j ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (row i)
  have two : ∑ i, ∑ j, (w j)^2 * B i j ≤ 0 := by
    rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) one
    intro i _
    exact sum_congr rfl fun j _ => by rw [bs j i]
  have bound (i j : I) :
      2 * (w i * w j * A i j) ≤ w i ^ 2 * B i j + w j ^ 2 * B i j := by
    by_cases h : j = i
    · subst j; simp [B]; linarith
    have e : A i j ≤ B i j := by simp [B,h]
    have p : 0 ≤ B i j := by simp [B,h]
    linarith only [mul_nonneg (sq_nonneg (w i - w j)) p,
      mul_le_mul_of_nonneg_left e (mul_nonneg (hw i) (hw j))]
  have tot := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => bound i j
  simp only [← mul_sum, sum_add_distrib] at tot one
  linarith

noncomputable def mass (f : I → X → ℝ) (i : I) := ∑ x, f i x
noncomputable def mix (w : I → ℝ) (f : I → X → ℝ) (x : X) := ∑ i, w i * f i x
noncomputable def cross (f g : I → X → ℝ) (i j : I) (x : X) :=
  f i x * mass g j - g i x * mass f j + (f j x * mass g i - g j x * mass f i)
noncomputable def defect (f g : I → X → ℝ) (i j : I) :=
  31 * ∑ x, |cross f g i j x| - 22 * (mass f i * mass g j + mass f j * mass g i)

lemma bilinear (w p q : I → ℝ) :
    ∑ i, ∑ j, w i * w j * (p i * q j) = (∑ i, w i*p i) * ∑ j, w j*q j := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma total (w : I → ℝ) (f : I → X → ℝ) :
    ∑ i, w i * mass f i = ∑ x, mix w f x := by
  simp only [mass, mix, mul_sum]
  rw [sum_comm]

lemma determinant (w : I → ℝ) (f g : I → X → ℝ) (x : X) :
    ∑ i, ∑ j, w i * w j * cross f g i j x =
    2 * (mix w f x * (∑ y, mix w g y) - (∑ y, mix w f y) * mix w g x) := by
  have bil (p q : I → X → ℝ) : ∑ i, ∑ j, w i * w j * (p i x * mass q j) =
      mix w p x * ∑ y, mix w q y := by
    rw [bilinear w (fun i => p i x) (mass q), total]
    rfl
  have rev (p q : I → X → ℝ) : ∑ i, ∑ j, w i * w j * (p j x * mass q i) =
      mix w p x * ∑ y, mix w q y := by
    rw [sum_comm, ← bil]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w j)]
  simp only [cross,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,bil,rev]
  ring

theorem two_row_envelope [DecidableEq I] (f g : I → X → ℝ)
    (row : ∀ i, ∑ j, (if j = i then defect f g i j else max (defect f g i j) 0) ≤ 0)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : 0 < ∑ x, mix w f x) (hg : 0 < ∑ x, mix w g x) :
    (1/2 : ℝ) * ∑ x, |mix w f x / (∑ y, mix w f y) -
      mix w g x / (∑ y, mix w g y)| ≤ 11/31 := by
  have sym (i j) : defect f g i j = defect f g j i := by
    unfold defect cross
    rw [add_comm (mass f i * mass g j)]
    congr 2
    exact sum_congr rfl fun x _ => by rw [add_comm]
  have q := quadratic _ sym row w hw
  let F := ∑ x, mix w f x
  let G := ∑ x, mix w g x
  have bil : ∑ i, ∑ j, w i * w j * (mass f i * mass g j + mass f j * mass g i) = 2*(F*G) := by
    have eq : ∑ i, ∑ j, w i * w j * (mass f j * mass g i) =
        ∑ i, ∑ j, w i * w j * (mass f i * mass g j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w j)]
    simp only [mul_add, sum_add_distrib]
    rw [eq,bilinear,total,total,two_mul]
  have agg : 31 * ∑ i, ∑ j, ∑ x, w i * w j * |cross f g i j x| ≤ 22 * (2*(F*G)) := by
    rw [← bil]
    apply sub_nonpos.mp
    simp only [mul_sum, ← sum_sub_distrib]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) q
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← mul_sum]
    unfold defect
    ring
  have point (x : X) : 2 * |mix w f x * G - F * mix w g x| ≤
      ∑ i, ∑ j, w i * w j * |cross f g i j x| := by
    rw [← abs_of_pos (show (0:ℝ)<2 by norm_num), ← abs_mul]
    unfold F G
    rw [← determinant]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hw i) (hw j))]
  have h := sum_le_sum (s := univ) fun x _ => point x
  rw [← mul_sum, sum_comm (s := (univ : Finset X))] at h
  have hh := h.trans (le_of_eq (sum_congr rfl fun i _ => sum_comm (s := (univ : Finset X))))
  have fg : 0 < F * G := mul_pos hf hg
  change (1/2 : ℝ) * ∑ x, |mix w f x / F - mix w g x / G| ≤ _
  simp only [div_sub_div _ _ (show F ≠ 0 from hf.ne') (show G ≠ 0 from hg.ne'),
    abs_div, abs_of_pos fg, ← sum_div]
  rw [← mul_div_assoc, div_le_iff₀ fg]
  linarith only [hh,agg]

lemma mix_slack (f g : I → X → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 ≤ ∑ x, Balance.slack (f i x) (g i x)) :
    0 ≤ ∑ x, Balance.slack (mix w f x) (mix w g x) := by
  have point (x : X) : ∑ i, w i * Balance.slack (f i x) (g i x) ≤
      Balance.slack (mix w f x) (mix w g x) := by
    have tr : |mix w f x - 2 * mix w g x| ≤ ∑ i, w i * |f i x - 2*g i x| := by
      unfold mix
      rw [mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
      rw [mul_left_comm (2:ℝ), ← mul_sub, abs_mul, abs_of_nonneg (hw i)]
    unfold Balance.slack
    have e : ∑ i, w i * (7*g i x - f i x - 4*|f i x-2*g i x|) =
        7*mix w g x - mix w f x - 4*∑ i, w i * |f i x-2*g i x| := by
      simp only [mix,mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    linarith only [tr]
  apply le_trans _ (sum_le_sum (s := univ) fun x _ => point x)
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  rw [← mul_sum]
  exact mul_nonneg (hw i) (h i)

theorem three_row_envelope (f g : I → X → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pf : ∀ i x, 0 ≤ f i x) (pg : ∀ i x, 0 ≤ g i x)
    (hf : 0 < ∑ x, mix w f x) (hg : 0 < ∑ x, mix w g x)
    (a : ∀ i, 0 ≤ ∑ x, Balance.slack (f i x) (g i x))
    (b : ∀ i, 0 ≤ ∑ x, Balance.slack (g i x) (f i x)) :
    (1/2 : ℝ) * ∑ x, |mix w f x / (∑ y, mix w f y) -
      mix w g x / (∑ y, mix w g y)| ≤ 1/2 :=
  Balance.half _ _ hf hg
    (fun x => sum_nonneg fun i _ => mul_nonneg (hw i) (pf i x))
    (fun x => sum_nonneg fun i _ => mul_nonneg (hw i) (pg i x))
    (mix_slack _ _ w hw a) (mix_slack _ _ w hw b)

end PC000657.Envelope
#print axioms PC000657.Envelope.two_row_envelope
#print axioms PC000657.Envelope.three_row_envelope
