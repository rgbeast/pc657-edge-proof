module
public import EdgeLayerMix
@[expose] public section
namespace PC000657.Edge.LayerMix
open Finset CountScore
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {c : CaseKey} {j : Pos c}
  (T : FixedTable j) (F : Ω → Count c)
  (split : ∀ B, ∑ i, F i B = 9 * T.icount B)
  (hz : ∀ i, 0 < CountScore.total (c := c) (F i))

include split hz in
theorem step_le (π : Orders c) (a : Fin 5) (n U : ℕ) :
    T.step π a n (U/100) ≤
      (mix T F split hz).E (fun i => upper (c := c) (F i) π a n (U/100)) := by
  let X := switchColor π a n
  let Y := switchColor π a (n+1)
  let μ := mix T F split hz
  let f := fun (B : Pos c → Fin 5 → Bool) i => (F i B : ℝ) / CountScore.total (c := c) (F i)
  have h := μ.upper_convex (f (fun i x => decide (x ≠ X i ∧ x ≠ Y i)))
    (f (fun i x => decide (x ≠ X i))) (f (fun i x => decide (x ≠ Y i)))
    (U/100) (by positivity) (by intro i; unfold f; positivity)
  dsimp only [f,μ] at h
  rw [count_eq T F split hz _ (fun i x => x ≠ X i ∧ x ≠ Y i) (fun _ _ => decide_eq_true_iff),
      count_eq T F split hz _ (fun i x => x ≠ X i) (fun _ _ => decide_eq_true_iff),
      count_eq T F split hz _ (fun i x => x ≠ Y i) (fun _ _ => decide_eq_true_iff)] at h
  exact h

include split hz in
theorem average_le (U : ℕ) (a : Fin 5) (ha : a ∉ missing c.mask) :
    T.average (U/100) a ≤ (mix T F split hz).E (fun i => cost (c := c) (F i) U a) := by
  let μ := mix T F split hz
  have h := μ.mono fun i => avg_bound (c := c) (F i) (hz i) U a ha
  refine le_trans ?_ h
  rw [Mix.swap (f := fun π i => (Fintype.card (Orders c) : ℝ)⁻¹ *
    ∑ t : Pos c, (c.deg (π t) : ℝ) * upper (c := c) (F i) π a t.val (U/100))]
  apply sum_le_sum
  intro π _
  rw [Mix.scale,Mix.swap (f := fun t i => (c.deg (π t) : ℝ) *
    upper (c := c) (F i) π a t.val (U/100))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro t _
  rw [Mix.scale]
  exact mul_le_mul_of_nonneg_left (step_le T F split hz π a t.val U) (by positivity)

end
end PC000657.Edge.LayerMix
