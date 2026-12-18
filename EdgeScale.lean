module
public import EdgeInterval
@[expose] public section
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
