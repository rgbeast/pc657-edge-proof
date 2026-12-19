module
public import EdgePairFast
@[expose] public section
namespace PC000657.Edge.Cube
open Finset

abbrev P := Equiv.Perm (Fin 3)
abbrev p012 : P := Equiv.refl _
abbrev p021 : P := Equiv.swap 1 2
abbrev p102 : P := Equiv.swap 0 1
abbrev p120 : P := p021.trans p102
abbrev p201 : P := p102.trans p021
abbrev p210 : P := Equiv.swap 0 2

theorem sum_six (f : P → ℤ) :
    ∑ π, f π = f p012 + (f p021 + (f p102 + (f p120 + (f p201 + f p210)))) := by
  have h : (univ : Finset P) = {p012,p021,p102,p120,p201,p210} := by decide +kernel
  rw [h]
  repeat rw [sum_insert (by decide +kernel)]
  rw [sum_singleton]

inductive Stage where
  | waiting
  | moving
  | done

open Stage

def stage (π : P) (t i : Fin 3) : Stage :=
  if (π.symm i).val < t.val then done
  else if (π.symm i).val = t.val then moving else waiting

abbrev Charge := Fin 3 → Stage → Stage → Stage → ℤ

def along (g : Charge) (π : P) :=
  ∑ t : Fin 3, g (π t) (stage π t 0) (stage π t 1) (stage π t 2)

def edges (g : Charge) :=
  2 * (g 0 moving waiting waiting + g 1 waiting moving waiting + g 2 waiting waiting moving +
    g 0 moving done done + g 1 done moving done + g 2 done done moving) +
    (g 0 moving done waiting + g 0 moving waiting done +
     g 1 done moving waiting + g 1 waiting moving done +
     g 2 done waiting moving + g 2 waiting done moving)

theorem edges_eq (g : Charge) : ∑ π, along g π = edges g := by
  rw [sum_six]
  simp only [along,Fin.sum_univ_three]
  change (g 0 moving waiting waiting + g 1 done moving waiting + g 2 done done moving) +
    ((g 0 moving waiting waiting + g 2 done waiting moving + g 1 done moving done) +
    ((g 1 waiting moving waiting + g 0 moving done waiting + g 2 done done moving) +
    ((g 1 waiting moving waiting + g 2 waiting done moving + g 0 moving done done) +
    ((g 2 waiting waiting moving + g 0 moving waiting done + g 1 done moving done) +
     (g 2 waiting waiting moving + g 1 waiting moving done + g 0 moving done done))))) = edges g
  unfold edges
  ring

abbrev key (c : CaseKey) : CaseKey := {c with k := 3}

def before (a : Fin 5) : Stage → Fin 5
  | done => 0
  | _ => a

def afterStep (a : Fin 5) : Stage → Fin 5
  | waiting => a
  | _ => 0

theorem stages (c : CaseKey) (π : P) (a : Fin 5) (t i : Fin 3) :
    before a (stage π t i) = switchColor (c := key c) π a t.val i ∧
    afterStep a (stage π t i) = switchColor (c := key c) π a (t.val+1) i := by
  change before a (stage π t i) = (if (π.symm i).val < t.val then 0 else a) ∧
    afterStep a (stage π t i) = (if (π.symm i).val < t.val+1 then 0 else a)
  unfold stage
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega

abbrev Counts := (Fin 3 → Fin 5 → Bool) → ℕ

def price (c : CaseKey) (F : Counts) (U Z : ℕ) (a : Fin 5)
    (i : Fin 3) (state : Fin 3 → Stage) :=
  let L := fun j => before a (state j)
  let R := fun j => afterStep a (state j)
  let A := F fun j x => decide (x ≠ L j)
  let B := F fun j x => decide (x ≠ R j)
  let C := F fun j x => decide (x ≠ L j ∧ x ≠ R j)
  ((key c).deg i : ℤ) * Pair.numerator U Z C A B

def charge (c : CaseKey) (F : Counts) (U Z : ℕ) (a : Fin 5) : Charge :=
  fun i x y z => price c F U Z a i ![x,y,z]

def schedules (c : CaseKey) (F : Counts) (U Z : ℕ) (a : Fin 5) :=
  ∑ π : P, ∑ t : Fin 3,
    let S := fun n i => switchColor (c := key c) π a n i
    let A := F fun i x => decide (x ≠ S t.val i)
    let B := F fun i x => decide (x ≠ S (t.val+1) i)
    let C := F fun i x => decide (x ≠ S t.val i ∧ x ≠ S (t.val+1) i)
    ((key c).deg (π t) : ℤ) * Pair.numerator U Z C A B

theorem schedules_eq (c : CaseKey) (F : Counts) (U Z : ℕ) (a : Fin 5) :
    schedules c F U Z a = edges (charge c F U Z a) := by
  rw [← edges_eq]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro t _
  have eq : ![stage π t 0,stage π t 1,stage π t 2] = stage π t := by
    funext i
    fin_cases i <;> rfl
  rw [charge,eq]
  simp only [price,(stages c π a t _).1,(stages c π a t _).2]

def verify (c : CaseKey) (F : Counts) (U : ℕ) :=
  let mass := fun a : Fin 5 =>
    if a ∉ missing c.mask then F (fun _ x => decide (x ≠ a)) else 0
  let Z := ∑ a, mass a
  let cost := fun a : Fin 5 => if a ∉ missing c.mask then
    ((ceilDiv (edges (charge c F U Z a)) 300).toNat : ℤ) else 0
  Pair.scoreRow (key c) mass Z cost

theorem verify_eq (c : CaseKey) (F : Counts) (U : ℕ) :
    verify c F U = FixedTable.verifyUsing (c := key c) F U := by
  have size : (50 * (Fintype.card P : ℤ)) = 300 := by decide +kernel
  simp only [verify,← schedules_eq,← size]
  rfl

def check (c : CaseKey) (j : Pos (key c)) (U : ℕ) (bs : List Panel) :=
  Pool.tables j fun T => !T.ordered || bs.all (verify c T.count U)

theorem check_eq (c : CaseKey) (j : Pos (key c)) (U : ℕ) (bs : List Panel) :
    check c j U bs = Pool.check j U bs := by
  simp only [check,verify_eq,Pool.check,Compact.verify]

def entry (e : Entry) :=
  check e.key (1 : Fin 3) e.U e.panels

theorem entry_sound (e : Entry) (hk : e.key.k = 3) (h : entry e = true) :
    ∀ b ∈ e.panels, IntegerChecks e b := by
  obtain ⟨⟨k,m,f,g,d,r,l⟩,U,bs⟩ := e
  change k = 3 at hk
  subst k
  erw [entry,check_eq] at h
  intro b hb j hj
  have eq : j = (1 : Fin 3) := Fin.ext hj
  subst j
  exact (Compact.check_spec _ _ _).mp (Pool.tables_sound _ _ h) b hb

def all := (book.filter fun e => e.key.k == 3).all entry

theorem all_sound (h : all = true) : checkArity 3 = true := by
  apply (checkArity_spec _).mpr
  intro e he hk
  exact entry_sound e hk (List.all_eq_true.mp h e (List.mem_filter.mpr ⟨he,by simp [hk]⟩))

end PC000657.Edge.Cube
#print axioms PC000657.Edge.Cube.schedules_eq
#print axioms PC000657.Edge.Cube.all_sound
