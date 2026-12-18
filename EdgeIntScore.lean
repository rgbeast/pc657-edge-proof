module
public import EdgeInteger
public import EdgeScale
@[expose] public section
namespace PC000657.Edge
open Finset
variable {J : Type} [Fintype J]

def intScore (w Q Z A B P S c M V T L N R r : ℤ) (X Y : J → ℤ) : ℤ :=
  let H := Q*A-r*Z-(Q-r)*B
  let W := (Q-r)*w*Q^2*Z+c*w*Q^2-R*(2*Q-r)*S+T*H*Q*w+(M*B-V*Z)*w*Q^2
  let G := (Q-r)*(R*S-w*Q^2*Z)+V*B*w*Q^2+L*H*w*Q
  let D := ∑ j, (N*(w*X j-P)+w*Y j-S)^2
  G + ceilDiv (W^2) (4*M*w*Q^2*Z) + ceilDiv (R*Q*D) (4*N*w*Z)

theorem ceil_bound (x y : ℤ) (hy : 0 < y) : x ≤ ceilDiv x y * y :=
  (ceilDiv_le _ _ _ hy).mp le_rfl

set_option maxHeartbeats 1200000 in
theorem intScore_sound (w Q Z A B P S c M V T L N R r : ℤ) (X Y : J → ℤ)
    (hw : 0 < w) (hq : 0 < Q) (hz : 0 < Z) (hm : 0 < M) (hn : 0 < N)
    (test : 125 * intScore w Q Z A B P S c M V T L N R r X Y ≤ -(w*Q^3*Z)) :
    Mix.score (M/(Q : ℝ)) (V/(Q : ℝ)) (T/(Q : ℝ)) (L/(Q : ℝ)) (N/(Q : ℝ))
      (R/(Q : ℝ)) (A/(Z : ℝ)) (B/(Z : ℝ)) ((c : ℝ)/(Q*(Z : ℝ)))
      ((S : ℝ)/(w*(Q : ℝ)*Z)) (fun j => X j/(Z : ℝ)-P/(w*(Z : ℝ)))
      (fun j => Y j/(Q*(Z : ℝ))-S/(w*(Q : ℝ)*Z)) (r/(Q : ℝ)) ≤ -1/125 := by
  let H := Q*A-r*Z-(Q-r)*B
  let W := (Q-r)*w*Q^2*Z+c*w*Q^2-R*(2*Q-r)*S+T*H*Q*w+(M*B-V*Z)*w*Q^2
  let G := (Q-r)*(R*S-w*Q^2*Z)+V*B*w*Q^2+L*H*w*Q
  let D := ∑ j, (N*(w*X j-P)+w*Y j-S)^2
  let u := ceilDiv (W^2) (4*M*w*Q^2*Z)
  let v := ceilDiv (R*Q*D) (4*N*w*Z)
  have up : W^2 ≤ u*(4*M*w*Q^2*Z) := ceil_bound _ _ (by positivity)
  have vp : R*Q*D ≤ v*(4*N*w*Z) := ceil_bound _ _ (by positivity)
  apply Mix.scaled w Q Z A B P S c M V T L N R r (fun j => X j) (fun j => Y j)
    (by exact_mod_cast hw) (by exact_mod_cast hq) (by exact_mod_cast hz)
    (by exact_mod_cast hm) (by exact_mod_cast hn) H W G u v
  · unfold H; push_cast; rfl
  · unfold W; push_cast; rfl
  · unfold G; push_cast; rfl
  · exact_mod_cast up
  · have real := Int.cast_le (R := ℝ) |>.mpr vp
    unfold D at real
    push_cast at real
    exact real
  · rw [le_div_iff₀ (by norm_num),mul_comm _ (125 : ℝ)]
    change 125 * (G+u+v) ≤ -(w*Q^3*Z) at test
    exact_mod_cast test

end PC000657.Edge
#print axioms PC000657.Edge.intScore_sound
