module
public import EdgeNatScore
@[expose] public section
namespace PC000657.Edge.NatScore
open Diff

theorem up_bound (a b : ℕ) (hb : 0 < b) : a ≤ up a b * b := by
  have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((a+b-1)/b))
  rw [Nat.succ_mul] at h
  unfold up
  omega

theorem round_bound (x : ℤ) (a b : ℕ) (hb : 0 < b) (h : x ≤ (a : ℤ)) :
    ceilDiv x b ≤ (up a b : ℤ) := by
  rw [ceilDiv_le _ _ _ (by positivity)]
  exact h.trans (by exact_mod_cast up_bound a b hb)

theorem test_sound (s : Moments) (b : Panel) (r : ℕ)
    (hw : 0 < s.w) (hz : 0 < s.Z) (hm : 0 < b.M) (hn : 0 < b.N) (hr : r ≤ 1000)
    (ok : test s b r = true) : 125 * s.score b r ≤ -((s.w : ℤ)*1000000000*s.Z) := by
  have h₂ : r ≤ 2000 := by omega
  have bound : s.score b r ≤ (G s b r).val +
      (up (W s b r).square (4*b.M*s.w*1000000*s.Z) : ℤ) +
      (up (b.hi*1000*(D s b).pos) (4*b.N*s.w*s.Z) : ℤ) := by
    unfold Moments.score
    dsimp only
    refine add_le_add (add_le_add ?_ ?_) ?_
    · simp only [G,H,plus_val,scale_val,minus_val,times_val,int_val,nat_val,Nat.cast_mul,
        Nat.cast_sub hr,Nat.cast_ofNat]
      exact le_of_eq (by ring)
    · have e := round_bound ((W s b r).val^2) (W s b r).square
        (4*b.M*s.w*1000000*s.Z) (by positivity) (by rw [square_val])
      simp only [W,H,plus_val,scale_val,minus_val,times_val,int_val,nat_val,Nat.cast_mul,
        Nat.cast_sub hr,Nat.cast_sub h₂,Nat.cast_ofNat] at e
      convert e using 3 <;> first | rfl | ring
    · have e := round_bound ((b.hi : ℤ)*1000*(D s b).val) (b.hi*1000*(D s b).pos)
        (4*b.N*s.w*s.Z) (by positivity) (by
          push_cast
          exact mul_le_mul_of_nonneg_left (pos_val _) (by positivity))
      simp only [D,plus_val,scale_val,int_val,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
      exact e
  unfold test at ok
  simp only [decide_eq_true_eq] at ok
  have cast := Int.ofNat_le.mpr ok
  push_cast at cast
  unfold val at bound
  omega

theorem good_sound (s : Moments) (b : Panel) (ok : good s b = true) :
    s.good b = true := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hw,hz,hm,hn,hl,hh⟩,a⟩,c⟩ := ok
  exact decide_eq_true ⟨hw,hz,hm,hn,test_sound s b _ hw hz hm hn hl a,
    test_sound s b _ hw hz hm hn hh c⟩

end PC000657.Edge.NatScore
#print axioms PC000657.Edge.NatScore.good_sound
