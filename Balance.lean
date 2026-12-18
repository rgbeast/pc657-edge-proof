module
public import Mixing
@[expose] public section
namespace PC000657.Balance
open Finset

variable {ι : Type} [Fintype ι]

/-- The slack in the comparison at a ratio of totals equal to two. -/
noncomputable def slack (a b : ℝ) := 7*b - a - 4*|a-2*b|

lemma slack_min (a b : ℝ) : slack a b = min (3*a-b) (15*b-5*a) := by
  unfold slack
  cases le_total a (2*b) with
  | inl h => rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
  | inr h => rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring

/-- Within each class a negative term is offset by any other member. -/
lemma grouped {κ : Type} [Fintype κ] [DecidableEq κ] (key : ι → κ) (d : ι → ℝ)
    (other : ∀ i, d i < 0 → ∃ j, key j = key i ∧ i ≠ j)
    (pair : ∀ i j, key j = key i → i ≠ j → d i < 0 → 0 ≤ d i + d j) :
    0 ≤ ∑ i, d i := by
  classical
  rw [← sum_fiberwise univ key]
  apply sum_nonneg
  intro k _
  let S := univ.filter fun i => key i = k
  by_cases h : ∀ i ∈ S, 0 ≤ d i
  · exact sum_nonneg h
  push Not at h
  obtain ⟨i,hi,hd⟩ := h
  obtain ⟨j,e,ne⟩ := other i hd
  have ki := (mem_filter.mp hi).2
  have hj : j ∈ S.erase i := mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,e.trans ki⟩⟩
  have le : d j ≤ ∑ l ∈ S.erase i, d l := by
    apply single_le_sum _ hj
    intro l hl
    have hp := pair i l ((mem_filter.mp (mem_erase.mp hl).2).2.trans ki.symm)
      (mem_erase.mp hl).1.symm hd
    linarith
  change 0 ≤ ∑ l ∈ S, d l
  rw [← add_sum_erase S d hi]
  linarith [pair i j e ne hd]

lemma distant (f g : ι → ℝ) (F G : ℝ) (ef : ∑ i, f i = F) (eg : ∑ i, g i = G)
    (hg : 0 ≤ G) (big : 2*G ≤ F) (pos : ∀ i, 0 ≤ g i)
    (u : 0 ≤ ∑ i, slack (f i) (g i)) :
    ∑ i, |f i * G - F * g i| ≤ F*G := by
  simp only [slack, sum_sub_distrib, ← mul_sum, ef, eg] at u
  calc
    _ ≤ ∑ i, (G * |f i - 2*g i| + (F-2*G)*g i) := by
      apply sum_le_sum
      intro i _
      rw [show f i * G - F * g i = G * (f i-2*g i) - (F-2*G)*g i by ring]
      exact (abs_sub ..).trans (by rw [abs_mul, abs_of_nonneg hg,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr big) (pos i))])
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, eg]
      linarith only [mul_nonneg hg u, mul_nonneg hg (sub_nonneg.mpr big), sq_nonneg G]

theorem half (f g : ι → ℝ) (hf : 0 < ∑ i, f i) (hg : 0 < ∑ i, g i)
    (pf : ∀ i, 0 ≤ f i) (pg : ∀ i, 0 ≤ g i)
    (u : 0 ≤ ∑ i, slack (f i) (g i)) (v : 0 ≤ ∑ i, slack (g i) (f i)) :
    (1/2 : ℝ) * ∑ i, |f i / (∑ j, f j) - g i / (∑ j, g j)| ≤ 1/2 := by
  let F := ∑ i, f i
  let G := ∑ i, g i
  have fg : 0 < F * G := mul_pos hf hg
  change (1/2 : ℝ) * ∑ i, |f i / F - g i / G| ≤ _
  simp only [div_sub_div _ _ (show F ≠ 0 from hf.ne') (show G ≠ 0 from hg.ne'),
    abs_div, abs_of_pos fg, ← sum_div]
  rw [← mul_div_assoc, div_le_iff₀ fg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total (2*G) F with big | small
  · exact distant f g F G rfl rfl hg.le big pg u
  rcases le_total (2*F) G with big | small'
  · have h := distant g f G F rfl rfl hf.le big pf v
    rw [mul_comm G F] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro i _
    rw [abs_sub_comm, mul_comm F, mul_comm (f i)]
  have pt (i : ι) : 3 * |f i * G - F * g i| ≤
      (2*F-G) * |f i-2*g i| + (2*G-F) * |g i-2*f i| := by
    rw [← abs_of_pos (show (0:ℝ)<3 by norm_num), ← abs_mul,
      show 3*(f i*G-F*g i) = (2*F-G)*(f i-2*g i)-(2*G-F)*(g i-2*f i) by ring]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr small'),
      abs_of_nonneg (sub_nonneg.mpr small)])
  have tot := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at tot
  simp only [slack, sum_sub_distrib, ← mul_sum] at u v
  linarith only [tot, mul_nonneg (sub_nonneg.mpr small') u,
    mul_nonneg (sub_nonneg.mpr small) v, sq_nonneg (F-G)]

end PC000657.Balance
