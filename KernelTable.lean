module
public import Std
@[expose] public section
namespace PC000657.Tables
abbrev C := Fin 5
abbrev W := C × C

/-- If the second output is pinned, use just one copy of each future color. -/
def allowedOutput (full : Bool) (t b : C) (i x : W) : Prop :=
  x.1 ≠ x.2 ∧ x.1 ≠ t ∧ x.1 ≠ i.1 ∧
    (if full then x.2 ≠ b ∧ x.2 ≠ i.2 ∧ i.1 ≠ i.2 else x.2 = b ∧ i.2 = 0)

instance (full : Bool) (t b : C) (i x : W) : Decidable (allowedOutput full t b i x) := by
  unfold allowedOutput
  split <;> infer_instance

abbrev Grid (α : Type) := Vector (Vector α 5) 5

def build {α : Type} (f : W → α) : Grid α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f (i,j)

def read {α : Type} (a : Grid α) (x : W) : α := a[x.1.val][x.2.val]

def sum5 (f : C → Int) := f 0 + f 1 + f 2 + f 3 + f 4

def total (f : W → Int) := sum5 fun i => sum5 fun j => f (i,j)

def fast (d : C) (p x : W) := total fun v =>
  if v.1 ≠ 0 ∧ v.1 ≠ x.1 ∧ v.1 ≠ p.1 ∧ v.2 ≠ d ∧ v.2 ≠ x.2 ∧ v.2 ≠ p.2 ∧ v.1 ≠ v.2
  then 1 else 0

def massZ (f : W → W → Int) := fun i => total (f i)

def defectZ (f g : W → W → Int) (F G : W → Int) (i j : W) :=
  let a := F i
  let b := G i
  let c := F j
  let d := G j
  31 * (total fun x => Int.ofNat (Int.natAbs (f i x * d - g i x * c + (f j x * b - g j x * a)))) - 22 * (a*d+c*b)

def checkRows (f g : W → W → Int) (F G : W → Int) : Prop :=
  ∀ a b : C, (total fun j => (if j = (a,b) then defectZ f g F G (a,b) j else max (defectZ f g F G (a,b) j) 0)) ≤ 0

instance (f g : W → W → Int) (F G : W → Int) : Decidable (checkRows f g F G) := by
  unfold checkRows
  infer_instance

def atRow (f : Grid (Grid Int)) (i : W) := read (read f i)

def check (f g : Grid (Grid Int)) : Prop :=
  checkRows (atRow f) (atRow g) (read (build (massZ (atRow f)))) (read (build (massZ (atRow g))))

instance (f g : Grid (Grid Int)) : Decidable (check f g) := by
  unfold check
  infer_instance

def mask (full : Bool) (t b : C) (k : Grid Int) : Grid (Grid Int) :=
  build fun i => build fun x => if allowedOutput full t b i x then read k x else 0

def cached (full : Bool) (d t b : C) (p : W) := mask full t b (build (fast d p))

def good (full : Bool) (d t b : C) : Prop :=
  ∀ a u c v : C, a ≠ u → c ≠ v →
    check (cached full d t b (a,u)) (cached full d t b (c,v))

instance (full : Bool) (d t b : C) : Decidable (good full d t b) := by
  unfold good
  infer_instance


def valid : Prop :=
  ∀ (full : Bool) (d t b : C), (d = 0 ∨ d = 1) → t ≠ 0 →
    (full = true → b ≠ d) → good full d t b

instance : Decidable valid := by
  unfold valid
  infer_instance

end PC000657.Tables
