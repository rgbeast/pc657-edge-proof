module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PC000657.Amplification
open Finset

noncomputable def bit (x : Bool) : ℝ := if x then 2/3 else 1/3
noncomputable def law (n : ℕ) (flip : Bool) (x : Fin n → Bool) :=
  ∏ i, bit (if flip then !(x i) else x i)

lemma norm (n : ℕ) (flip : Bool) : ∑ x, law n flip x = 1 := by
  have h : (∑ x : Bool, bit (if flip then !x else x)) = 1 := by
    cases flip <;> norm_num [bit]
  simpa only [h,one_pow,law] using
    (Fintype.sum_pow (fun x => bit (if flip then !x else x)) n).symm

lemma common (n : ℕ) (x : Fin n → Bool) :
    min (law n false x) (law n true x) ≤ (17/36:ℝ)^n := by
  have prod : law n false x * law n true x = (2/9:ℝ)^n := by
    unfold law
    rw [← prod_mul_distrib]
    have h (i : Fin n) :
        bit (if false then !(x i) else x i) * bit (if true then !(x i) else x i) = 2/9 := by
      cases e : x i <;> norm_num [bit]
    rw [prod_congr rfl (fun i _ => h i)]
    simp only [prod_const,card_univ,Fintype.card_fin]
  have sq : law n false x * law n true x ≤ ((17/36:ℝ)^n)^2 := by
    rw [prod, ← pow_mul, mul_comm n, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  by_contra! bad
  have h := lt_min_iff.mp bad
  have z : 0 ≤ (17/36:ℝ)^n := pow_nonneg (by norm_num) _
  rw [pow_two] at sq
  exact (not_lt.mpr sq) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.1.le z)
    (mul_lt_mul_of_pos_left h.2 (z.trans_lt h.1)))

/-- On independent binary outputs the overlap decays exponentially. -/
theorem lower (n : ℕ) :
    1 - (17/18:ℝ)^n ≤ (1/2:ℝ) * ∑ x, |law n false x - law n true x| := by
  have point (x : Fin n → Bool) :
      law n false x + law n true x - 2 * (17/36:ℝ)^n ≤ |law n false x - law n true x| := by
    have h := common n x
    rcases le_total (law n false x) (law n true x) with e | e
    · rw [min_eq_left e] at h
      rw [abs_of_nonpos (sub_nonpos.mpr e)]
      linarith
    · rw [min_eq_right e] at h
      rw [abs_of_nonneg (sub_nonneg.mpr e)]
      linarith
  have h := sum_le_sum (s := univ) fun x _ => point x
  have c : ∑ _ : Fin n → Bool, (17/36:ℝ)^n = (17/18:ℝ)^n := by
    have r := Fintype.sum_pow (fun _ : Bool => (17/36:ℝ)) n
    rw [show (∑ _ : Bool, (17/36:ℝ)) = 17/18 by norm_num] at r
    simpa only [prod_const,card_univ,Fintype.card_fin] using r.symm
  rw [sum_sub_distrib, sum_add_distrib, norm, norm, ← mul_sum, c] at h
  linarith

end PC000657.Amplification
#print axioms PC000657.Amplification.lower
