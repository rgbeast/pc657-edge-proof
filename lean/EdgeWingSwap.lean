module
public import EdgeCut
public import EdgePairSwap
@[expose] public section
namespace PC000657.Edge.Wing
open Finset Cube
abbrev K (h : ℕ) : CaseKey := ⟨3,0,1,1,3,h,3⟩
abbrev mid (h : ℕ) : Pos (K h) := 1
abbrev flip : P := Equiv.swap 0 2
variable {h : ℕ}

theorem sides (i : Pos (K h)) : (K h).side i = 1 := by simp [K,CaseKey.side]

theorem flip_mid (i : Fin 3) : flip i = 1 ↔ i = 1 := by
  exact flip.injective.eq_iff (a := i) (b := 1)

def rev (T : FixedTable (mid h)) : FixedTable (mid h) where
  masks i := T.masks (flip i)
  diag i := T.diag (flip i)
  arm i := by
    have a := T.arm (flip i)
    have deg : (K h).deg (flip i) = (K h).deg i := by
      change Fin 3 at i
      fin_cases i <;> rfl
    have inc : incidence (mid h) (flip i) = incidence (mid h) i := by
      change Fin 3 at i
      fin_cases i <;> rfl
    rw [inc,deg] at a
    exact a
  center := T.center
  edge i hi := by
    have e := T.edge (flip i) (mt (flip_mid i).mp hi)
    rw [sides] at e ⊢
    exact e

def mirror (g : Charge) : Charge := fun i x y z => g (flip i) z y x

theorem edge_swap (g : Charge) : edges (mirror g) = edges g := by
  have a : flip 0 = 2 := rfl
  have b : flip 1 = 1 := rfl
  have c : flip 2 = 0 := rfl
  simp only [edges,mirror,a,b,c]
  ring

abbrev ofT (T : FixedTable (mid h)) : Cut.Table (K h) := Compact.ofTable T

theorem join_swap (T : FixedTable (mid h)) (a b u v p q : Fin 5) :
    Cut.join (c := K h) (ofT (rev T)) a b u v p q =
    Cut.join (c := K h) (ofT T) p q u v a b := by
  unfold Cut.join
  dsimp only
  congr 1
  funext i
  rw [mul_comm (Cut.wing _ _ _ _ i)]
  rfl

theorem price_swap (T : FixedTable (mid h)) (U Z : ℕ) (a : Fin 5) :
    Cut.price3 (c := K h) (ofT (rev T)) U Z a =
    mirror (Cut.price3 (c := K h) (ofT T) U Z a) := by
  funext i x y z
  have deg : (key (K h)).deg (flip i) = (key (K h)).deg i := by
    fin_cases i <;> rfl
  simp only [Cut.price3,mirror,join_swap,deg]

theorem rev_eq (T : FixedTable (mid h)) (U : ℕ) :
    (rev T).verify U = T.verify U := by
  have m : Cut.mass (c := K h) (ofT (rev T)) = Cut.mass (c := K h) (ofT T) := by
    funext a
    simp only [Cut.mass,join_swap]
  have s : Cut.stats (c := K h) (ofT (rev T)) U = Cut.stats (c := K h) (ofT T) U := by
    simp only [Cut.stats,m,price_swap,edge_swap]
  rw [← Compact.verify_eq,← Compact.verify_eq,← Cut.stats_eq (c := K h),← Cut.stats_eq (c := K h)]
  exact congrArg Moments.good s

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.rev_eq
