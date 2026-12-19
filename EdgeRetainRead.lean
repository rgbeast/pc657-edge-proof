module
public import EdgeSharedOrder
public import EdgeSum
public import EdgeRetainRows
@[expose] public section
namespace PC000657.Edge.Retain
open Finset Fiber
open Private (bit bit_eq)
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (R : Plan v) (σ : Perm)

def localValue (r : Row R p (I 1)) (i : Kid v) (a : Fin 5) :=
  (if a ∈ selected R r i then (1 : ℝ) else 0) * factorAt R (minimalOf r.1) i a

structure Rep {c : CaseKey} (r : Row R p (I 1)) (T : Cut.Table c) : Prop where
  weight : ∀ i a, (T.weight i (σ a) : ℝ) = localValue I R r (I i) a
  edge : ∀ (i : Fin 3), i ≠ 1 → ∀ a b,
    ((if T.diag i = 0 then 1 else (colors (T.diag i) \ {σ a,σ b}).card : ℕ) : ℝ) =
      diagonalWeight (minimalOf r.1) (I i) (I 1) a b

def kept (r : Row R p (I 1)) (B : Fin 3 → Fin 5 → Bool) (i : Kid v) (a : Fin 5) : ℝ :=
  if B (I.symm i) (σ a) then localValue I R r i a else 0

theorem msg {c : CaseKey} (r : Row R p (I 1)) (T : Cut.Table c) (h : Rep I R σ (c := c) r T)
    (B : Fin 3 → Fin 5 → Bool) (i : Fin 3) (ne : i ≠ 1) (b : Fin 5) :
    (∑ a, kept I R σ r B (I i) a * diagonalWeight (minimalOf r.1) (I i) (I 1) a b) =
    (FixedTable.message (T.diag i)
      (fun x => if B i x then T.weight i x else 0) (σ b) : ℝ) := by
  rw [FixedTable.message_eq,Nat.cast_sum]
  apply Fintype.sum_equiv σ
  intro a
  rw [Nat.cast_mul,h.edge i ne]
  simp only [kept,Equiv.symm_apply_apply,Nat.cast_ite,Nat.cast_zero,h.weight]

theorem separate (r : Row R p (I 1)) (P : Word v → Prop) [DecidablePred P]
    (B : Fin 3 → Fin 5 → Bool) (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then data R r x else 0) =
    ∑ b, kept I R σ r B (I 1) b * ∏ i ∈ wings (I 1),
      ∑ a, kept I R σ r B i a * diagonalWeight (minimalOf r.1) i (I 1) a b := by
  rw [← separate_sum (I 1) (kept I R σ r B (I 1))
    (fun i b a => kept I R σ r B i a * diagonalWeight (minimalOf r.1) i (I 1) a b)]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← mul_assoc]
  have prod : (∏ i, kept I R σ r B i (x i)) = kept I R σ r B (I 1) (x (I 1)) *
      ∏ i ∈ wings (I 1), kept I R σ r B i (x i) :=
    (mul_prod_erase _ (fun i => kept I R σ r B i (x i)) (mem_univ (I 1))).symm
  rw [← prod]
  split
  next h =>
    unfold data
    refine congrArg₂ (· * ·) ?_ rfl
    apply prod_congr rfl
    intro i _
    have t := (rep x).mp h (I.symm i)
    rw [I.apply_symm_apply] at t
    simp only [kept,t,ite_true,localValue]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt (rep x).mpr h)
    rw [prod_eq_zero (mem_univ (I i)) (by simp [kept,hi]),zero_mul]

theorem split_count {c : CaseKey} (r : Row R p (I 1)) (T : Cut.Table c)
    (h : Rep I R σ (c := c) r T) (P : Word v → Prop) [DecidablePred P]
    (B : Fin 3 → Fin 5 → Bool) (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then data R r x else 0) = (T.count B : ℝ) := by
  rw [separate I R σ r P B rep,Cut.split_count (c := c),Nat.cast_sum]
  apply Fintype.sum_equiv σ
  intro b
  rw [Shared.wings_eq,prod_pair (I.injective.ne (by decide : (0 : Pos Fiber.K) ≠ 2))]
  rw [msg I R σ r T h B 0 (by decide),msg I R σ r T h B 2 (by decide),
    Nat.cast_mul,Nat.cast_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [kept,Equiv.symm_apply_apply,Nat.cast_ite,Nat.cast_zero,h.weight]

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.split_count
