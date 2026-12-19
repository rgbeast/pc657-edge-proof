module
public import EdgeLayerTest
public import EdgeLayerRename
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Cube
open Private (M)

namespace Hybrid
open Pool
def arms (y : ℕ) (l r : Weights) (a b : M) : Cut.Table (K 3) where
  weight := ![l,unpack y,r]
  diag := ![a,0,b]

variable (y : ℕ) (l r : Weights) (a b : M)
theorem join_flip (i j k n p q : Fin 5) :
    Cut.join (c := K 3) (arms y r l b a) i j k n p q =
    Cut.join (c := K 3) (arms y l r a b) p q k n i j := by
  unfold Cut.join
  dsimp only
  congr 1
  funext x
  rw [mul_comm (Cut.wing _ _ _ _ x)]
  rfl

theorem price_flip (U Z : ℕ) (c : Fin 5) :
    Cut.price3 (c := K 3) (arms y r l b a) U Z c =
    mirror (Cut.price3 (c := K 3) (arms y l r a b) U Z c) := by
  funext i x s z
  have deg : (key (K 3)).deg (flip i) = (key (K 3)).deg i := by
    fin_cases i <;> rfl
  simp only [Cut.price3,mirror,join_flip y l r a b,deg]

theorem swap (U : ℕ) : (arms y r l b a).verify U = (arms y l r a b).verify U := by
  have m : Cut.mass (c := K 3) (arms y r l b a) = Cut.mass (c := K 3) (arms y l r a b) := by
    funext x
    simp only [Cut.mass,join_flip y l r a b]
  have s : Cut.stats (c := K 3) (arms y r l b a) U =
      Cut.stats (c := K 3) (arms y l r a b) U := by
    simp only [Cut.stats,m,price_flip y l r a b,edge_swap]
  rw [← Cut.stats_eq (c := K 3),← Cut.stats_eq (c := K 3),s]

theorem transport (σ : Perm) (z : σ 0 = 0) (o : σ 1 = 1) (L R L' R' : Weights) (a b : M)
    (el : ∀ i, L' (σ i) = L i) (er : ∀ i, R' (σ i) = R i)
    (ha : a ∈ Private.triples) (hb : b ∈ Private.triples)
    {y v : ℕ} (e : ∀ i, unpack v (σ i) = unpack y i) :
    Change (arms y L R a b) (arms v L' R' (ren σ a) (ren σ b)) σ := by
  refine ⟨z,o,?_,?_,?_⟩
  · intro i x
    change Fin 3 at i
    fin_cases i
    · exact el x
    · exact e x
    exact er x
  · have nz (m : M) (hm : m ∈ Private.triples) : m ≠ 0 := by
      rintro rfl
      exact absurd hm (by decide)
    intro i
    change Fin 3 at i
    fin_cases i
    · exact iff_of_false (nz _ ((triple_ren σ a).mpr ha)) (nz _ ha)
    · rfl
    exact iff_of_false (nz _ ((triple_ren σ b).mpr hb)) (nz _ hb)
  intro i x
  change Fin 3 at i
  fin_cases i
  · exact colors_mem σ (colors a) x
  · change σ x ∈ colors 0 ↔ x ∈ colors 0
    rw [show colors 0 = ∅ by decide]
    simp
  exact colors_mem σ (colors b) x

end Hybrid
end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.Hybrid.swap
