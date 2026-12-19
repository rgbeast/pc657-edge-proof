module
public import EdgeTraverse
@[expose] public section
namespace PC000657.Edge.FixedTable
open Finset

-- The two sums are independent of the central color.
def message (m : Fin 32) (w : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if m = 0 then fun _ => ∑ a, w a
  else
    let total := ∑ a, w a
    let base := ∑ a, w a * (colors m \ {a}).card
    fun b => if b ∈ colors m then base - (total - w b) else base

theorem message_eq (m : Fin 32) (w : Fin 5 → ℕ) (b : Fin 5) :
    message m w b = ∑ a, w a * (if m = 0 then 1 else (colors m \ {a,b}).card) := by
  by_cases hz : m = 0
  · simp [message,hz]
  simp only [message,hz,↓reduceIte]
  have step (a : Fin 5) :
      (colors m \ {a,b}).card + (if b ∈ colors m ∧ a ≠ b then 1 else 0) =
        (colors m \ {a}).card := by
    have eq : colors m \ {a,b} = (colors m \ {a}).erase b := by
      ext x
      simp [and_comm,and_assoc]
    rw [eq]
    by_cases h : b ∈ colors m ∧ a ≠ b
    · rw [ite_eq_left h]
      exact card_erase_add_one (by simp [h.1,Ne.symm h.2])
    rw [ite_eq_right h,add_zero,erase_eq_of_notMem (by simpa [ne_comm] using h)]
  have eq : ∑ a, w a * (colors m \ {a}).card =
      (∑ a, w a * (colors m \ {a,b}).card) +
      ∑ a, w a * (if b ∈ colors m ∧ a ≠ b then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [← mul_add,step]
  rw [eq]
  by_cases hb : b ∈ colors m
  · have sub : ∑ a, w a * (if b ∈ colors m ∧ a ≠ b then 1 else 0) =
        (∑ a, w a) - w b := by
      have total := sum_erase_add (s := univ) w (mem_univ b)
      rw [← total,Nat.add_sub_cancel]
      simp only [hb,true_and,mul_ite,mul_one,mul_zero,← sum_filter]
      congr 1
      ext a
      simp
    rw [ite_eq_left hb,sub,Nat.add_sub_cancel]
  simp [hb]

variable {c : CaseKey} {j : Pos c} (T : FixedTable j)

def factorCount (B : Pos c → Fin 5 → Bool) :=
  let w := fun i a => if B i a then iarm (T.masks i) a else 0
  let msg := fun i => message (T.diag i) (w i)
  ∑ b, w j b * ∏ i ∈ outerPos j, msg i b

theorem factorCount_eq : T.factorCount = T.icount := by
  funext B
  simp only [factorCount,icount,message_eq,ite_mul,zero_mul]

def verifyUsing (count : (Pos c → Fin 5 → Bool) → ℕ) (U : ℕ) (b : Panel) :=
  let mass := fun a : Fin 5 =>
    if a ∉ missing c.mask then count (fun _ x => decide (x ≠ a)) else 0
  let Z := ∑ a, mass a
  let switch := fun π a n => count (fun i x => decide (x ≠ switchColor π a n i))
  let common := fun π a n => count (fun i x =>
    decide (x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i))
  let num := fun π a n =>
    let s := Nat.sqrt (1000^2 * common π a n * Z)
    50000*(Z : ℤ) - U*(s : ℤ) + 5*(U : ℤ)^2 * max (switch π a n) (switch π a (n+1))
  let cost := fun a : Fin 5 => if a ∉ missing c.mask then
    ((ceilDiv (∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℤ) * num π a t.val)
      (50 * (Fintype.card (Orders c) : ℤ))).toNat : ℤ) else 0
  let X := fun a : Rest c => (mass a.val : ℤ)
  let Y := fun a : Rest c => cost a.val
  let w := Fintype.card (Rest c)
  let score := intScore w 1000 Z (mass 0) (mass 1)
    (∑ a, X a) (∑ a, Y a) (cost 1) b.M b.V b.T b.B b.N b.hi
  let bound := -((w : ℤ)*1000^3*Z)
  decide (0 < w ∧ 0 < Z ∧ 0 < b.M ∧ 0 < b.N ∧
    125 * score b.lo X Y ≤ bound ∧ 125 * score b.hi X Y ≤ bound)

def factorVerify := verifyUsing (c := c) T.factorCount

theorem factorVerify_eq : T.factorVerify = T.verify := by
  rw [factorVerify,factorCount_eq]
  rfl

end PC000657.Edge.FixedTable
namespace PC000657.Edge

def factorEntry (e : Entry) :=
  (List.finRange e.key.k).all fun j =>
    if j.val = (if e.key.k = 1 then 0 else 1) then
      visitTables (c := e.key) j fun T => e.panels.all fun b => T.factorVerify e.U b
    else true

theorem factorEntry_eq : factorEntry = entryCheck := by
  funext e
  simp only [factorEntry,entryCheck,FixedTable.factorVerify_eq]

def factorArity (k : ℕ) := (book.filter (fun e => e.key.k == k)).all factorEntry

theorem factorArity_eq : factorArity = checkArity := by
  funext k
  rw [factorArity,factorEntry_eq,checkArity]

end PC000657.Edge
#print axioms PC000657.Edge.FixedTable.factorVerify_eq
#print axioms PC000657.Edge.factorArity_eq
