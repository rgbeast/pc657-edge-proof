module
public import EdgeMoments
@[expose] public section
namespace PC000657.Edge.Matrix
open Finset Pair
abbrev Mat := Fin 5 → Fin 5 → ℕ
abbrev Pred5 := Fin 5 → Bool

def exceptP (a : Fin 5) : Pred5 := fun i => decide (i ≠ a)
def doubleP (a : Fin 5) : Pred5 := fun i => decide (i ≠ a ∧ i ≠ 0)

def rect (M : Mat) (f g : Pred5) :=
  ∑ i, if f i then ∑ j, if g j then M i j else 0 else 0

theorem transpose (M : Mat) (f g : Pred5) :
    rect M f g = rect (fun j i => M i j) g f := by
  unfold rect
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

def total (M : Mat) := ∑ i, ∑ j, M i j
def left (M : Mat) (i : Fin 5) := ∑ j, M i j
def right (M : Mat) (j : Fin 5) := ∑ i, M i j

def Q (M : Mat) (a b : Fin 5) :=
  total M - right M b - (left M a - M a b)

theorem q_eq (M : Mat) (a b : Fin 5) :
    rect M (exceptP a) (exceptP b) = Q M a b := by
  have h : ∑ i, except (M i) b = total M - right M b := by
    have eq (i : Fin 5) : except (M i) b + M i b = ∑ j, M i j := by
      rw [← except_eq,← sum_filter]
      have s : (univ.filter fun j => j ≠ b) = univ.erase b := by ext; simp
      rw [s,sum_erase_add _ _ (mem_univ b)]
    have e : (∑ i, except (M i) b) + right M b = total M := by
      rw [right,← sum_add_distrib]
      exact sum_congr rfl fun i _ => eq i
    omega
  simp only [rect,exceptP,decide_eq_true_eq,except_eq]
  rw [except,h]
  rfl

def commonL (M : Mat) (a b : Fin 5) :=
  Q M a b - if a = 0 then 0 else left M 0 - M 0 b

def commonR (M : Mat) (a b : Fin 5) :=
  Q M a b - if b = 0 then 0 else right M 0 - M a 0

theorem left_eq (M : Mat) (a b : Fin 5) :
    rect M (doubleP a) (exceptP b) = commonL M a b := by
  rw [commonL,← q_eq]
  simp only [rect,doubleP,exceptP,decide_eq_true_eq,except_eq,both_eq]
  rfl

theorem right_eq (M : Mat) (a b : Fin 5) :
    rect M (exceptP a) (doubleP b) = commonR M a b := by
  rw [commonR,← q_eq,transpose,transpose M (exceptP a) (exceptP b)]
  simp only [rect,doubleP,exceptP,decide_eq_true_eq,except_eq,both_eq]
  rfl

abbrev key (m d h : ℕ) : CaseKey := ⟨2,m,1,0,d,h,0⟩

def count (M : Mat) (B : Fin 2 → Pred5) := rect M (B 0) (B 1)

def raw (m d h : ℕ) (M : Mat) (U Z : ℕ) (a : Fin 5) :=
  ∑ π : Orders (key m d h), ∑ t : Pos (key m d h),
    let S := fun n => count M fun i x => decide (x ≠ switchColor π a n i)
    let C := count M fun i x => decide
      (x ≠ switchColor π a t.val i ∧ x ≠ switchColor π a (t.val+1) i)
    ((key m d h).deg (π t) : ℤ) * numerator U Z C (S t.val) (S (t.val+1))

def reduced (d h : ℕ) (M : Mat) (U Z : ℕ) (a : Fin 5) :=
  let A := Q M a a
  let B := Q M 0 a
  let C := Q M a 0
  let D := Q M 0 0
  (d * numerator U Z (commonL M a a) A B +
    h * numerator U Z (commonR M 0 a) B D) +
  (h * numerator U Z (commonR M a a) A C +
    d * numerator U Z (commonL M a 0) C D)

def duplicate (a : Fin 5) : Pred5 := fun i => decide (i ≠ a ∧ i ≠ a)

theorem reduced_eq (m d h : ℕ) (M : Mat) (U Z : ℕ) (a : Fin 5) :
    raw m d h M U Z a = reduced d h M U Z a := by
  have dup : duplicate = exceptP := by
    funext b i
    simp [duplicate,exceptP]
  unfold raw
  rw [sum_two,Fin.sum_univ_two,Fin.sum_univ_two]
  let A := rect M (exceptP a) (exceptP a)
  let B := rect M (exceptP 0) (exceptP a)
  let C := rect M (exceptP a) (exceptP 0)
  let D := rect M (exceptP 0) (exceptP 0)
  change (d * numerator U Z (rect M (doubleP a) (duplicate a)) A B +
      h * numerator U Z (rect M (duplicate 0) (doubleP a)) B D) +
    (h * numerator U Z (rect M (duplicate a) (doubleP a)) A C +
      d * numerator U Z (rect M (doubleP a) (duplicate 0)) C D) = _
  simp only [A,B,C,D,dup,left_eq,right_eq,q_eq,reduced]

def stats (m d h U : ℕ) (M : Mat) :=
  let mass := fun a : Fin 5 => if a ∉ missing m then Q M a a else 0
  let Z := ∑ a, mass a
  let cost := fun a : Fin 5 => if a ∉ missing m then
    ((ceilDiv (reduced d h M U Z a) 100).toNat : ℤ) else 0
  Moments.ofRow (key m d h) mass Z cost

theorem stats_eq (m d h U : ℕ) (M : Mat) :
    (stats m d h U M).good = FixedTable.verifyUsing (c := key m d h) (count M) U := by
  let mass := fun a : Fin 5 => if a ∉ missing m then rect M (exceptP a) (exceptP a) else 0
  let Z := ∑ a, mass a
  change _ = scoreRow (key m d h) mass Z (fun a => if a ∉ missing m then
    ((ceilDiv (raw m d h M U Z a) (50 * (Fintype.card (Equiv.Perm (Fin 2)) : ℤ))).toNat : ℤ)
    else 0)
  have size : (50 * (Fintype.card (Equiv.Perm (Fin 2)) : ℤ)) = 100 := by decide +kernel
  simp only [stats,Moments.good_eq,Z,mass,q_eq,size,reduced_eq]

end PC000657.Edge.Matrix
#print axioms PC000657.Edge.Matrix.stats_eq
