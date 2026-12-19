module
public import EdgeNatTimed
public import EdgeSingleTest
public import EdgeCenterTest
public import EdgeNatRows
@[expose] public section
namespace PC000657.Edge.NatCube
open Cut NatScore
open Private (M bit)

def arm (w : Weights) (a : M) (u v i : Color) :=
  if a = 0 then cut w u v else cut (fun j => w j * Linked.cell a j i) u v

theorem arm_eq (w : Weights) {a : M} (ha : a = 0 ∨ a ∈ Private.triples) :
    arm w a = wing a w := by
  funext u v i
  rcases ha with e|ha
  · simp only [arm,wing,e,↓reduceIte]
  have card := (Private.triples_ok a).mp ha
  have nz : a ≠ 0 := by rintro rfl; exact absurd card (by decide)
  simp only [arm,wing,kernel,nz,card,↓reduceIte]

def count (L T R : Weights) (a b : M) : Count :=
  fun u v i j p q => cut (fun k => T k * (arm L a u v k * arm R b p q k)) i j

theorem count_eq {c : CaseKey} (T : Table c) (ha : T.diag 0 ∈ Private.triples)
    (hb : T.diag 2 = 0 ∨ T.diag 2 ∈ Private.triples) :
    count (T.weight 0) (T.weight 1) (T.weight 2) (T.diag 0) (T.diag 2) =
      Cut.join (c := c) T := by
  unfold count
  rw [arm_eq _ (.inr ha),arm_eq _ hb]
  rfl

def row (c : CaseKey) (f : Count) (fee : ℕ → Color → ℤ) :=
  let m := fun i => f i i i i i i
  let Z := sum5 m
  let cost := fun i => ((ceilDiv (fee Z i) 300).toNat : ℤ)
  Moments.ofRow (Cube.key c) m Z cost

def single (U : ℕ) (f : Count) :=
  row OneDiag.D f fun Z i => (bill f 3 2 2 U Z i).val

def center (U : Timed.Rates) (f : Count) :=
  row Center.D f fun Z i => (timedBill f 2 3 3 U Z i).val

def shared (U : ℕ) (f : Count) :=
  row Shared.K f fun Z i => max (bill f 2 3 2 U Z i).val
    (max (bill f 2 2 3 U Z i).val (bill f 1 3 3 U Z i).val)

theorem mass_eq {c : CaseKey} (T : Table c) (hc : c.mask = 0) :
    mass (c := c) T = fun i => Cut.join (c := c) T i i i i i i := by
  funext i
  unfold mass
  rw [hc,show missing 0 = ∅ by decide]
  simp

theorem single_eq (U : ℕ) (T : Table OneDiag.D) :
    single U (Cut.join (c := OneDiag.D) T) = stats (c := OneDiag.D) T U := by
  have e (Z : ℕ) (i : Color) :
      (bill (Cut.join (c := OneDiag.D) T) 3 2 2 U Z i).val =
        Cube.edges (price3 (c := OneDiag.D) T U Z i) := bill_val (c := OneDiag.D) T U Z i
  have ok (i : Color) : i ∉ missing OneDiag.D.mask := by
    rw [show missing OneDiag.D.mask = ∅ by decide]; simp
  simp only [single,row,stats,mass_eq (c := OneDiag.D) T rfl,e,ok,not_false_eq_true,↓reduceIte]

theorem center_eq (U : Timed.Rates) (T : Table Center.D) :
    center U (Cut.join (c := Center.D) T) = Timed.stats Center.D T U := by
  have e (Z : ℕ) (i : Color) :
      (timedBill (Cut.join (c := Center.D) T) 2 3 3 U Z i).val =
        Cube.edges (Timed.atStep U (fun u => price3 (c := Center.D) T u Z i)) :=
    timedBill_val (c := Center.D) T U Z i
  have ok (i : Color) : i ∉ missing Center.D.mask := by
    rw [show missing Center.D.mask = ∅ by decide]; simp
  simp only [center,row,Timed.stats,mass_eq (c := Center.D) T rfl,e,ok,not_false_eq_true,↓reduceIte]

theorem shared_eq (U : ℕ) (T : Table Shared.K) :
    shared U (Cut.join (c := Shared.K) T) = Shared.stats T U := by
  have e (d : CaseKey) (Z : ℕ) (i : Color) :
      (bill (Cut.join (c := Shared.K) T) d.d d.h d.l U Z i).val =
        Cube.edges (price3 (c := d) (Shared.rekey d T) U Z i) :=
    bill_val (c := d) (Shared.rekey d T) U Z i
  unfold Shared.stats Shared.chargeMax
  simp only [mass_eq (c := Shared.K) T rfl,← e]
  rfl
end PC000657.Edge.NatCube
