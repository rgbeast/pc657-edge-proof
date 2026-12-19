module
public import EdgeLayerTest
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Cube
open Private (M)

variable (y : ℕ) (l r a b : M)

theorem join_flip (i j k n p q : Fin 5) :
    Cut.join (c := K 2) (make 2 y r l b a) i j k n p q =
    Cut.join (c := K 2) (make 2 y l r a b) p q k n i j := by
  unfold Cut.join
  dsimp only
  congr 1
  funext x
  rw [mul_comm (Cut.wing _ _ _ _ x)]
  rfl

theorem price_flip (U Z : ℕ) (c : Fin 5) :
    Cut.price3 (c := K 2) (make 2 y r l b a) U Z c =
    mirror (Cut.price3 (c := K 2) (make 2 y l r a b) U Z c) := by
  funext i x s z
  have deg : (key (K 2)).deg (flip i) = (key (K 2)).deg i := by
    fin_cases i <;> rfl
  simp only [Cut.price3,mirror,join_flip y l r a b,deg]

theorem swap (U : ℕ) : (make 2 y r l b a).verify U = (make 2 y l r a b).verify U := by
  have m : Cut.mass (c := K 2) (make 2 y r l b a) = Cut.mass (c := K 2) (make 2 y l r a b) := by
    funext x
    simp only [Cut.mass,join_flip y l r a b]
  have s : Cut.stats (c := K 2) (make 2 y r l b a) U =
      Cut.stats (c := K 2) (make 2 y l r a b) U := by
    simp only [Cut.stats,m,price_flip y l r a b,edge_swap]
  rw [← Cut.stats_eq (c := K 2),← Cut.stats_eq (c := K 2),s]

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.swap
