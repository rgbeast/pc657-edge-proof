module
public import EdgeWingTest
@[expose] public section
namespace PC000657.Edge.Wing
open Pool Finset
open Private (M)

def digit (x : ℕ) (a : M) (i : Fin 5) :=
  2 * unpack x i + if i ∈ colors a then 1 else 0

theorem small (x : ℕ) (a : M) (i : Fin 5) : digit x a i < 32 := by
  have ht : unpack x i < 16 := Nat.mod_lt _ (by decide)
  unfold digit
  split <;> omega

def pairCode (z : ℕ) (b : M) (y : ℕ) (i : Fin 5) :=
  digit y 0 i + 32 * digit z b i

def code (z : ℕ) (b : M) (x : ℕ) (a : M) (y : ℕ) (i : Fin 5) :=
  digit x a i + 32 * pairCode z b y i

theorem column (h x y z : ℕ) (a b : M) (i : Fin 5) :
    (table h x y z a b).column i = code z b x a y i := by
  unfold Compact.column
  rw [Fin.sum_univ_three]
  change 32^0 * digit x a i + 32^1 * digit y 0 i + 32^2 * digit z b i = _
  unfold code pairCode
  ring

theorem order_code {h x y z : ℕ} {a b : M}
    (ok : (table h x y z a b).ordered = true) :
    Private.sorted (digit z b) = true ∧ Private.sorted (pairCode z b y) = true ∧
      Private.sorted (code z b x a y) = true := by
  have m : ∀ i : Fin 5, 2 ≤ i.val → i ∈ remaining (K h).mask := by
    intro i hi
    change i ∈ remaining 0
    fin_cases i <;> first | decide | simp at hi
  simp only [Compact.ordered,Bool.and_eq_true,decide_eq_true_eq,column] at ok
  have e := ok.1.1 (m 2 (by decide)) (m 3 (by decide))
  have f := ok.1.2 (m 3 (by decide)) (m 4 (by decide))
  have mono {l r u v : ℕ} (hi : r < 32) (le : l + 32*u ≤ r + 32*v) : u ≤ v := by omega
  have e' := mono (small x a 2) e
  have f' := mono (small x a 3) f
  exact ⟨decide_eq_true ⟨mono (small y 0 2) e',mono (small y 0 3) f'⟩,
    decide_eq_true ⟨e',f'⟩,decide_eq_true ⟨e,f⟩⟩

def core (h U : ℕ) (bs : List Panel) (z : ℕ) (b : M) (y x : ℕ) (a : M) :=
  !(decide (label (unpack x) a ≤ label (unpack z) b) && Private.sorted (code z b x a y)) ||
    bs.all (Cut.stats (c := K h) (table h x y z a b) U).good

def middle (h U : ℕ) (bs : List Panel) (z : ℕ) (b : M) (y : ℕ) :=
  !Private.sorted (pairCode z b y) ||
    pool22.values.all fun x => Private.triples.all (core h U bs z b y x)

def right (h U : ℕ) (bs : List Panel) (t : Tree) (z : ℕ) (b : M) :=
  !Private.sorted (digit z b) || t.values.all (middle h U bs z b)

def fast (h U : ℕ) (bs : List Panel) (t : Tree) :=
  pool22.values.all fun z => Private.triples.all (right h U bs t z)

theorem fast_sound {h U : ℕ} {bs : List Panel} {t : Tree}
    (pass : fast h U bs t = true) : check h U bs t = true := by
  unfold check
  simp only [List.all_eq_true]
  intro z hz b hb x hx a ha y hy
  unfold test
  dsimp only
  by_cases o : (table h x y z a b).ordered = true
  · obtain ⟨p,q,s⟩ := order_code o
    have r := List.all_eq_true.mp (List.all_eq_true.mp pass z hz) b hb
    rw [right,p,Bool.not_true,Bool.false_or] at r
    have g := List.all_eq_true.mp r y hy
    rw [middle,q,Bool.not_true,Bool.false_or] at g
    have m := List.all_eq_true.mp (List.all_eq_true.mp g x hx) a ha
    rw [core,s] at m
    rw [o]
    exact m
  simp [o]

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.fast_sound
