module
public import EdgeLinked
public import EdgeCube
@[expose] public section
namespace PC000657.Edge.Cut
open Finset
abbrev Color := Fin 5

def sum5 (w : Weights) := w 0 + w 1 + w 2 + w 3 + w 4

theorem sum5_eq (w : Weights) : sum5 w = ∑ a, w a := by
  rw [show (univ : Finset Color) = {0,1,2,3,4} by decide]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [sum5,add_assoc]

def cut (w : Weights) (a b : Color) :=
  sum5 w - w a - if a = b then 0 else w b

theorem cut_eq (w : Weights) (a b : Color) :
    cut w a b = ∑ i, if i ≠ a ∧ i ≠ b then w i else 0 := by
  have e := Pair.except_eq (fun i => if i ≠ a then w i else 0) b
  conv_rhs at e => rw [Pair.except,Pair.except_eq,Pair.except,← sum5_eq]
  unfold cut
  rw [show (if a = b then 0 else w b) = (if b ≠ a then w b else 0) by simp [eq_comm],← e]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

def kernel (z : Fin 32) (a b : Color) :=
  if z = 0 then 1 else if (colors z).card = 3 then Linked.cell z a b
  else (colors z \ {a,b}).card

theorem kernel_eq (z : Fin 32) (a b : Color) :
    kernel z a b = if z = 0 then 1 else (colors z \ {a,b}).card := by
  unfold kernel
  split
  · rfl
  split
  next hz => exact (Linked.cell_eq hz _ _).symm
  rfl

def wing (z : Fin 32) (w : Weights) (a b : Color) : Weights :=
  if z = 0 then fun _ => cut w a b
  else fun i => cut (fun x => w x * kernel z x i) a b

theorem wing_eq (z : Fin 32) (w : Weights) (a b i : Color) :
    wing z w a b i =
    FixedTable.message z (fun x => if x ≠ a ∧ x ≠ b then w x else 0) i := by
  rw [FixedTable.message_eq]
  unfold wing
  split
  · simp [cut_eq]
  next hn => simp only [cut_eq,kernel_eq,hn,↓reduceIte,ite_mul,zero_mul]

abbrev Table (c : CaseKey) := Compact (c := Cube.key c) (1 : Fin 3)
variable {c : CaseKey}

def join (T : Table c) (a b u v p q : Color) :=
  let L := wing (T.diag 0) (T.weight 0) a b
  let R := wing (T.diag 2) (T.weight 2) p q
  cut (fun i => T.weight 1 i * (L i * R i)) u v

theorem split_count (T : Table c) (B : Fin 3 → Color → Bool) :
    T.count B =
    ∑ i, (if B 1 i then T.weight 1 i else 0) *
      (FixedTable.message (T.diag 0) (fun x => if B 0 x then T.weight 0 x else 0) i *
       FixedTable.message (T.diag 2) (fun x => if B 2 x then T.weight 2 x else 0) i) := by
  have e : outerPos (c := Cube.key c) (1 : Fin 3) = ({0,2} : Finset (Fin 3)) := by
    change (univ : Finset (Fin 3)).erase 1 = _
    decide
  unfold Compact.count
  dsimp only
  rw [e]
  apply sum_congr rfl
  intro i _
  rw [prod_pair (by decide : (0 : Fin 3) ≠ 2)]

theorem join_eq (T : Table c) (f g : Fin 3 → Color) :
    T.count (fun i x => decide (x ≠ f i ∧ x ≠ g i)) =
    join T (f 0) (g 0) (f 1) (g 1) (f 2) (g 2) := by
  rw [split_count,join]
  simp only [cut_eq,wing_eq,decide_eq_true_eq,ite_mul,zero_mul]

theorem single_eq (T : Table c) (f : Fin 3 → Color) :
    T.count (fun i x => decide (x ≠ f i)) =
    join T (f 0) (f 0) (f 1) (f 1) (f 2) (f 2) := by
  rw [← join_eq T f f]
  simp

open Cube

def price3 (T : Table c) (U Z : ℕ) (a : Color) : Charge :=
  fun i x y z =>
    let l := before a x
    let m := before a y
    let r := before a z
    let n := afterStep a x
    let p := afterStep a y
    let q := afterStep a z
    let A := join T l l m m r r
    let B := join T n n p p q q
    let C := join T l n m p r q
    ((key c).deg i : ℤ) * Pair.numerator U Z C A B

theorem price3_eq (T : Table c) (U Z : ℕ) (a : Color) :
    charge c T.count U Z a = price3 T U Z a := by
  funext i x y z
  unfold charge price
  dsimp only
  erw [join_eq,single_eq,single_eq]
  rfl

def mass (T : Table c) (a : Color) :=
  if a ∉ missing c.mask then join T a a a a a a else 0

def stats (T : Table c) (U : ℕ) :=
  let Z := sum5 (mass T)
  let cost := fun a : Color => if a ∉ missing c.mask then
    ((ceilDiv (edges (price3 T U Z a)) 300).toNat : ℤ) else 0
  Moments.ofRow (key c) (mass T) Z cost

theorem stats_eq (T : Table c) (U : ℕ) :
    (stats T U).good = T.verify U := by
  have e (a : Color) : T.count (fun _ x => decide (x ≠ a)) = join T a a a a a a :=
    single_eq T (fun _ => a)
  rw [Compact.verify,← Cube.verify_eq]
  simp only [stats,Moments.good_eq,sum5_eq,Cube.verify,price3_eq,mass,e]
  rfl

def entry (e : Entry) :=
  Pool.tables (c := key e.key) (1 : Fin 3) fun T =>
    !T.ordered || e.panels.all (stats (c := e.key) T e.U).good

theorem entry_eq (e : Entry) : entry e = Cube.entry e := by
  rw [entry,Cube.entry,check_eq,Pool.check]
  simp only [stats_eq]

def all := (book.filter fun e => e.key.k == 3).all entry

theorem all_sound (h : all = true) : checkArity 3 = true := by
  rw [all,funext entry_eq] at h
  exact Cube.all_sound h

end PC000657.Edge.Cut
#print axioms PC000657.Edge.Cut.all_sound
