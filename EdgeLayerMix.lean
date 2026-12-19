module
public import EdgeLayerJensen
public import EdgePalScore
@[expose] public section
namespace PC000657.Edge.LayerMix
open Finset CountScore
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {c : CaseKey} {j : Pos c}
  (T : FixedTable j) (F : Ω → Count c)
  (split : ∀ B, ∑ i, F i B = 9 * T.icount B)
  (hz : ∀ i, 0 < CountScore.total (c := c) (F i))

omit [Nonempty Ω] in
include split in
theorem masses (a : Fin 5) : ∑ i, mass (c := c) (F i) a = 9 * T.imass a := by
  unfold mass FixedTable.imass
  by_cases e : a ∉ missing c.mask
  · simpa only [ite_eq_left e] using split (fun _ x => decide (x ≠ a))
  simp [e]

omit [Nonempty Ω] in
include split in
theorem totals : ∑ i, CountScore.total (c := c) (F i) = 9 * T.itotal := by
  unfold CountScore.total FixedTable.itotal
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun a _ => masses T F split a

include split hz in
theorem positive : 0 < T.itotal := by
  have h := sum_pos (s := univ) (fun i _ => hz i) univ_nonempty
  rw [totals T F split] at h
  omega

def mix (split : ∀ B, ∑ i, F i B = 9 * T.icount B)
    (hz : ∀ i, 0 < CountScore.total (c := c) (F i)) : Mix Ω where
  w i := (CountScore.total (c := c) (F i) : ℝ) / (9 * T.itotal)
  pos _ := by positivity
  norm := by
    rw [← sum_div,← Nat.cast_sum,totals T F split]
    have p := positive T F split hz
    push_cast
    exact div_self (by positivity)

include split hz in
theorem normalize (f : Ω → ℕ) (x : ℕ) (hs : ∑ i, f i = 9 * x) :
    (mix T F split hz).E (fun i => (f i : ℝ) / CountScore.total (c := c) (F i)) = (x : ℝ) / T.itotal := by
  have p := positive T F split hz
  have eq (i : Ω) : (mix T F split hz).w i * ((f i : ℝ) / CountScore.total (c := c) (F i)) =
      (f i : ℝ) / (9 * T.itotal) := by
    have t := hz i
    simp only [mix]
    field_simp
  simp only [Mix.E,eq,← sum_div,← Nat.cast_sum,hs,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

include split hz in
theorem root_eq (a : Fin 5) :
    (mix T F split hz).E (fun i => root (c := c) (F i) a) = T.root a := by
  unfold root FixedTable.root
  rw [normalize T F split hz _ _ (masses T F split a),T.cast_itotal,T.cast_imass]

include split hz in
theorem count_eq (B : Pos c → Fin 5 → Bool) (P : Pos c → Fin 5 → Prop)
    (ok : ∀ i a, B i a = true ↔ P i a) :
    (mix T F split hz).E (fun i => (F i B : ℝ) / CountScore.total (c := c) (F i)) = T.count P / T.total := by
  rw [normalize T F split hz _ _ (split B),T.cast_itotal,T.cast_icount B P ok]

end
end PC000657.Edge.LayerMix
