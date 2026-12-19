module
public import EdgeNatWing
public import EdgeNatCube
@[expose] public section
namespace PC000657.Edge.Wing
open Pool Cut NatCube
open Private (M)

def arm (x : ℕ) (a : M) (u v i : Color) :=
  cut (fun j => unpack x j * Linked.cell a j i) u v

theorem arm_eq (x : ℕ) {a : M} (ha : a ∈ Private.triples) :
    arm x a = Cut.wing a (unpack x) := by
  have card := (Private.triples_ok a).mp ha
  have nz : a ≠ 0 := by rintro rfl; exact absurd card (by decide)
  funext u v i
  simp only [arm,Cut.wing,kernel,nz,card,↓reduceIte]

def counts (x y z : ℕ) (a b : M) : Count :=
  fun u v i j p q => cut (fun k => unpack y k * (arm x a u v k * arm z b p q k)) i j

theorem counts_eq (h x y z : ℕ) {a b : M} (ha : a ∈ Private.triples)
    (hb : b ∈ Private.triples) :
    counts x y z a b = Cut.join (c := K h) (table h x y z a b) := by
  unfold counts
  rw [arm_eq x ha,arm_eq z hb]
  rfl

def cubeStats (h U : ℕ) (f : Count) :=
  let m := fun i => f i i i i i i
  let Z := sum5 m
  let cost := fun i => (NatScore.up (bill f 3 h 3 U Z i).pos 300 : ℤ)
  Moments.ofRow (Cube.key (K h)) m Z cost

theorem cubeStats_eq (h U : ℕ) (T : Table (K h)) :
    cubeStats h U (Cut.join (c := K h) T) = Cut.stats (c := K h) T U := by
  have ok (i : Color) : i ∉ missing (K h).mask := by
    change i ∉ missing 0
    rw [show missing 0 = ∅ by decide]
    simp
  have fee (Z : ℕ) (i : Color) :
      NatScore.up (bill (Cut.join (c := K h) T) 3 h 3 U Z i).pos 300 =
        (ceilDiv (Cube.edges (price3 (c := K h) T U Z i)) 300).toNat := by
    rw [pos_round,← bill_val (c := K h)]
  have m : Cut.mass (c := K h) T = fun i => Cut.join (c := K h) T i i i i i i := by
    funext i
    exact ite_eq_left (ok i)
  simp only [cubeStats,Cut.stats,m,ok,not_false_eq_true,↓reduceIte,fee]

def cubeCore (h U : ℕ) (bs : List Panel) (z : ℕ) (b : M) (y x : ℕ) (a : M) :=
  !(decide (directLabel x a ≤ directLabel z b) && Private.sorted (directCode z b x a y)) ||
    bs.all (NatScore.good (cubeStats h U (counts x y z a b)))

theorem cubeCore_sound {h U : ℕ} {bs : List Panel} {z : ℕ} {b : M} {y x : ℕ}
    (hb : b ∈ Private.triples)
    (ok : Private.triples.all (cubeCore h U bs z b y x) = true) :
    Private.triples.all (core h U bs z b y x) = true := by
  apply natCore_sound
  apply List.all_eq_true.mpr
  intro a ha
  have e := List.all_eq_true.mp ok a ha
  rw [cubeCore,counts_eq h x y z ha hb,cubeStats_eq] at e
  exact e

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.cubeCore_sound
