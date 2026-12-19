module
public import EdgePair
@[expose] public section
namespace PC000657.Edge.Pair
open Finset

abbrev flip2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
abbrev id2 : Equiv.Perm (Fin 2) := Equiv.refl _

theorem sum_two (f : Equiv.Perm (Fin 2) → ℤ) :
    ∑ π, f π = f id2 + f flip2 := by
  have h : (univ : Finset (Equiv.Perm (Fin 2))) = {id2,flip2} := by decide +kernel
  rw [h,sum_pair (by decide +kernel : id2 ≠ flip2)]

def except (w : Weights) (a : Fin 5) := (∑ i, w i) - w a

def both (w : Weights) (a : Fin 5) :=
  except w a - if a = 0 then 0 else w 0

theorem except_eq (w : Weights) (a : Fin 5) :
    (∑ i, if i ≠ a then w i else 0) = except w a := by
  rw [except,← sum_erase_add _ w (mem_univ a),Nat.add_sub_cancel,← sum_filter]
  congr 1
  ext x
  simp

theorem both_eq (w : Weights) (a : Fin 5) :
    (∑ i, if i ≠ a ∧ i ≠ 0 then w i else 0) = both w a := by
  rw [both,← except_eq]
  have h := except_eq (fun i => if i ≠ a then w i else 0) 0
  unfold except at h
  rw [show (if a = 0 then 0 else w 0) = (if 0 ≠ a then w 0 else 0) by simp [eq_comm],← h]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

def numerator (U Z C A B : ℕ) : ℤ :=
  50000*(Z : ℤ) - U*(Nat.sqrt (1000^2*C*Z) : ℤ) + 5*(U : ℤ)^2 * max A B

def freeCount (x y : Weights) (B : Fin 2 → Fin 5 → Bool) :=
  (∑ a, if B 0 a then x a else 0) * (∑ b, if B 1 b then y b else 0)

theorem row_count (m d h x y : ℕ) :
    (row m d h x y).count = freeCount (Pool.unpack x) (Pool.unpack y) := by
  funext B
  have e : outerPos (mid m d h) = ({0} : Finset (Fin 2)) := by
    change (univ : Finset (Fin 2)).erase 1 = _
    decide
  unfold Compact.count
  dsimp only
  rw [e]
  unfold freeCount
  rw [mul_comm,sum_mul]
  apply sum_congr rfl
  intro b _
  erw [prod_singleton]
  rfl

def step (m d h : ℕ) (x y : Weights) (U Z : ℕ) (π : Orders (key m d h)) (a : Fin 5) (n : ℕ) :=
  let S := fun k => freeCount x y (fun i b => decide (b ≠ switchColor π a k i))
  let C := freeCount x y (fun i b =>
    decide (b ≠ switchColor π a n i ∧ b ≠ switchColor π a (n+1) i))
  numerator U Z C (S n) (S (n+1))

def schedule (m d h : ℕ) (x y : Weights) (U Z : ℕ) (a : Fin 5) :=
  ∑ π : Orders (key m d h), ∑ i : Pos (key m d h),
    ((key m d h).deg (π i) : ℤ) * step m d h x y U Z π a i.val

def fast (d h : ℕ) (x y : Weights) (U Z : ℕ) (a : Fin 5) :=
  let A := except x a * except y a
  let B := except x 0 * except y a
  let C := except x a * except y 0
  let D := except x 0 * except y 0
  (d * numerator U Z (both x a * except y a) A B +
    h * numerator U Z (except x 0 * both y a) B D) +
  (h * numerator U Z (except x a * both y a) A C +
    d * numerator U Z (both x a * except y 0) C D)

theorem fast_eq (m d h : ℕ) (x y : Weights) (U Z : ℕ) (a : Fin 5) :
    schedule m d h x y U Z a = fast d h x y U Z a := by
  have duplicate (w : Weights) (u : Fin 5) :
      (∑ i, if i ≠ u ∧ i ≠ u then w i else 0) = except w u := by
    simp only [and_self,except_eq]
  unfold schedule
  erw [sum_two,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [step,freeCount,decide_eq_true_eq,except_eq]
  dsimp only [fast]
  rw [← both_eq,← both_eq]
  conv_rhs =>
    lhs
    lhs
    rhs
    arg 3
    rhs
    rw [← duplicate]
  conv_rhs =>
    lhs
    rhs
    rhs
    arg 3
    lhs
    rw [← duplicate]
  conv_rhs =>
    rhs
    lhs
    rhs
    arg 3
    lhs
    rw [← duplicate]
  conv_rhs =>
    rhs
    rhs
    rhs
    arg 3
    rhs
    rw [← duplicate]
  rfl

def directMass (m : ℕ) (x y : Weights) (a : Fin 5) :=
  if a ∉ missing m then except x a * except y a else 0

def scoreRow (c : CaseKey) (mass : Weights) (Z : ℕ) (cost : Fin 5 → ℤ) (b : Panel) :=
  let X := fun a : Rest c => (mass a.val : ℤ)
  let Y := fun a : Rest c => cost a.val
  let w := Fintype.card (Rest c)
  let score := intScore w 1000 Z (mass 0) (mass 1)
    (∑ a, X a) (∑ a, Y a) (cost 1) b.M b.V b.T b.B b.N b.hi
  let bound := -((w : ℤ)*1000^3*Z)
  decide (0 < w ∧ 0 < Z ∧ 0 < b.M ∧ 0 < b.N ∧
    125 * score b.lo X Y ≤ bound ∧ 125 * score b.hi X Y ≤ bound)

def direct (m d h U : ℕ) (x y : Weights) :=
  let mass := directMass m x y
  let Z := ∑ a, mass a
  let cost := fun a : Fin 5 => if a ∉ missing m then
    ((ceilDiv (fast d h x y U Z a) 100).toNat : ℤ) else 0
  scoreRow (key m d h) mass Z cost

theorem direct_eq (m d h U x y : ℕ) :
    (row m d h x y).verify U = direct m d h U (Pool.unpack x) (Pool.unpack y) := by
  rw [Compact.verify,row_count]
  let X := Pool.unpack x
  let Y := Pool.unpack y
  let mass := fun a : Fin 5 => if a ∉ missing m then freeCount X Y (fun _ x => decide (x ≠ a)) else 0
  let Z := ∑ a, mass a
  have eq : mass = directMass m X Y := by
    funext a
    simp only [mass,freeCount,decide_eq_true_eq,except_eq,directMass]
  change scoreRow (key m d h) mass Z (fun a => if a ∉ missing m then
    ((ceilDiv (schedule m d h X Y U Z a)
      (50 * (Fintype.card (Equiv.Perm (Fin 2)) : ℤ))).toNat : ℤ) else 0) = _
  have size : (50 * (Fintype.card (Equiv.Perm (Fin 2)) : ℤ)) = 100 := by decide +kernel
  simp only [Z,eq,fast_eq,size,direct,X,Y]

def directTest (m d h U : ℕ) (bs : List Panel) (x y : ℕ) :=
  !(row m d h x y).ordered || bs.all (direct m d h U (Pool.unpack x) (Pool.unpack y))

theorem directTest_eq : directTest = test := by
  funext m d h U bs x y
  simp only [test,directTest,direct_eq]

end PC000657.Edge.Pair
#print axioms PC000657.Edge.Pair.directTest_eq
