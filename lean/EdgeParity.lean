module
public import EdgeFibers
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
abbrev Palette := Finset (Fin 5)

def hit (A : Palette) (b : Fin 5) : ℝ := if b ∈ A then 1 else 0

def volume (A B C : Palette) : ℝ := (A.card : ℝ) * B.card * C.card

def removed (A B C : Palette) (b : Fin 5) :=
  volume (A \ {b}) (B \ {b}) (C \ {b})

def penalty (A B C : Palette) (b : Fin 5) : ℝ :=
  hit A b * B.card * C.card + hit B b * A.card * C.card + hit C b * A.card * B.card

theorem hit_bounds (A : Palette) (h : 2 ≤ A.card) (b : Fin 5) :
    0 ≤ hit A b ∧ 2 * hit A b ≤ (A.card : ℝ) := by
  have hh : (2 : ℝ) ≤ A.card := by exact_mod_cast h
  unfold hit
  split <;> constructor <;> linarith

theorem remaining_card (A : Palette) (b : Fin 5) :
    ((A \ {b}).card : ℝ) = A.card - hit A b := by
  have e : A \ {b} = A.erase b := by ext; simp [and_comm]
  rw [e,hit]
  split
  next hb =>
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_erase_add_one hb
  next hb => rw [erase_eq_of_notMem hb,sub_zero]

theorem hit_sum (A : Palette) : ∑ b, hit A b = (A.card : ℝ) := by
  have eq : (univ.filter fun x => x ∈ A) = A := by ext; simp
  simp only [hit,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

theorem penalty_sum (A B C : Palette) : ∑ b, penalty A B C b = 3 * volume A B C := by
  simp only [penalty,sum_add_distrib,← sum_mul,hit_sum,volume]
  ring

theorem column_bounds (A B C : Palette) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : 2 ≤ C.card) (b : Fin 5) :
    3 * volume A B C ≤ 4 * removed A B C b + 2 * penalty A B C b ∧
    volume A B C ≤ removed A B C b + penalty A B C b := by
  obtain ⟨a0,a2⟩ := hit_bounds A ha b
  obtain ⟨b0,b2⟩ := hit_bounds B hb b
  obtain ⟨c0,c2⟩ := hit_bounds C hc b
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b2)) (sub_nonneg.mpr c2)
  have h' := mul_nonneg (mul_nonneg a0 b0) c0
  simp only [removed,volume,remaining_card,penalty]
  constructor
  · linarith only [h,h']
  have h1 := mul_nonneg (mul_nonneg a0 b0)
    (show 0 ≤ (C.card : ℝ) - hit C b by linarith)
  have h2 := mul_nonneg (mul_nonneg a0 c0) (Nat.cast_nonneg (α := ℝ) B.card)
  have h3 := mul_nonneg (mul_nonneg b0 c0) (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [h1,h2,h3]

theorem palette_bound (A B C : Palette) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : 2 ≤ C.card) (S : Palette) (hs : S.card = 3) (a : Fin 5) (na : a ∉ S) :
    5 * volume A B C ≤ 4 * (∑ b ∈ S, removed A B C b) + 2 * removed A B C a := by
  have h := sum_le_sum (s := S) fun b _ => (column_bounds A B C ha hb hc b).1
  rw [sum_const,hs,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h
  have le : ∑ b ∈ insert a S, penalty A B C b ≤ ∑ b, penalty A B C b := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro b _ _
    have h₁ := (hit_bounds A ha b).1
    have h₂ := (hit_bounds B hb b).1
    have h₃ := (hit_bounds C hc b).1
    unfold penalty
    positivity
  rw [sum_insert na,penalty_sum] at le
  norm_num at h
  linarith only [h,le,(column_bounds A B C ha hb hc a).2]

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.palette_bound
