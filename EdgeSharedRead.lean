module
public import EdgeSharedOrder
public import EdgeSum
@[expose] public section
namespace PC000657.Edge.Shared
open Finset Fiber
open Private (bit bit_eq)
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (f : Frame I) (σ : Perm)

def kept (r : Row p (I 1)) (B : Fin 3 → Fin 5 → Bool) (i : Kid v) (a : Fin 5) : ℝ :=
  if B (I.symm i) (σ a) then (if a ∈ selected r i then 1 else 0) else 0

theorem msg (r : Row p (I 1)) (B : Fin 3 → Fin 5 → Bool) (i : Fin 3)
    (S : Finset (Fin 5)) (h : S.card = 3)
    (eq : ∀ a b, diagonalWeight (minimalOf r.1) (I i) (I 1) a b = binary S a b) (b : Fin 5) :
    (∑ a, kept I σ r B (I i) a * diagonalWeight (minimalOf r.1) (I i) (I 1) a b) =
    (FixedTable.message (maskOf σ S)
      (fun x => if B i x then bit (maskOf σ (selected r (I i))) x else 0) (σ b) : ℝ) := by
  have nz : maskOf σ S ≠ 0 := by
    intro e
    have d := mask_size σ S
    rw [e,h] at d
    revert d
    decide
  rw [FixedTable.message_eq,Nat.cast_sum]
  apply Fintype.sum_equiv σ
  intro a
  simp only [kept,Equiv.symm_apply_apply,eq,ite_eq_right nz,Nat.cast_mul,bit_eq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← binary_mask σ S a b]
  rfl

theorem separate (r : Row p (I 1)) (P : Word v → Prop) [DecidablePred P]
    (B : Fin 3 → Fin 5 → Bool) (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then data r x else 0) =
    ∑ b, kept I σ r B (I 1) b * ∏ i ∈ wings (I 1),
      ∑ a, kept I σ r B i a * diagonalWeight (minimalOf r.1) i (I 1) a b := by
  rw [← separate_sum (I 1) (kept I σ r B (I 1))
    (fun i b a => kept I σ r B i a * diagonalWeight (minimalOf r.1) i (I 1) a b)]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← mul_assoc]
  have prod : (∏ i, kept I σ r B i (x i)) = kept I σ r B (I 1) (x (I 1)) *
      ∏ i ∈ wings (I 1), kept I σ r B i (x i) :=
    (mul_prod_erase _ (fun i => kept I σ r B i (x i)) (mem_univ (I 1))).symm
  rw [← prod]
  split
  next h =>
    unfold data
    refine congrArg₂ (· * ·) ?_ rfl
    apply prod_congr rfl
    intro i _
    have t := (rep x).mp h (I.symm i)
    rw [I.apply_symm_apply] at t
    simp only [kept,t,ite_true]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt (rep x).mpr h)
    rw [prod_eq_zero (mem_univ (I i)) (by simp [kept,hi]),zero_mul]

theorem split_count (r : Row p (I 1)) (P : Word v → Prop) [DecidablePred P]
    (B : Fin 3 → Fin 5 → Bool) (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then data r x else 0) = ((packed I f r σ).count B : ℝ) := by
  rw [separate I σ r P B rep,Cut.split_count (c := K),Nat.cast_sum]
  apply Fintype.sum_equiv σ
  intro b
  rw [wings_eq,prod_pair (I.injective.ne (by decide : (0 : Pos Fiber.K) ≠ 2))]
  have hl := (diag_exists I r 0 (by decide) f.left).choose_spec
  have hr := (diag_exists I r 2 (by decide) f.right).choose_spec
  rw [msg I σ r B 0 _ hl.1 hl.2,msg I σ r B 2 _ hr.1 hr.2,Nat.cast_mul,Nat.cast_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  change _ = ((if B 1 (σ b) then bit (Tm I r σ) (σ b) else 0 : ℕ) : ℝ)
  simp [kept,Tm,bit_eq]

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.split_count
