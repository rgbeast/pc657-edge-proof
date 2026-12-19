module
public import EdgeSharedRead
@[expose] public section
namespace PC000657.Edge.Shared
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (f : Frame I) (σ : Perm)

abbrev Id (p : Pins L) (I : Ix v) := Fin (Fintype.card (Row p (I 1)))

def F (i : Id p I) : CountScore.Count K := (packed I f (index p (I 1) i) σ).count
def mix (e : AtEdge v y p q) := (raw p q f.star).toMix e

variable (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (i : Id p I)

include use f in
theorem total_map :
    rootTotal p q v (data (index p (I 1) i)) = (CountScore.total (F I f σ i) : ℝ) := by
  rw [CountScore.total,Nat.cast_sum,rootTotal]
  apply Fintype.sum_equiv σ
  intro c
  simp only [CountScore.mass,use,Nat.cast_ite,Nat.cast_zero]
  split
  · apply split_count I f
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  rfl

include use f in
theorem read_map (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ j, B j (σ (x (I j))) = true) :
    (mix I f e).read P i = (F I f σ i B : ℝ) / CountScore.total (F I f σ i) := by
  change (∑ x, if P x then data (index p (I 1) i) x /
    rootTotal p q v (data (index p (I 1) i)) else 0) = _
  rw [← total_map I f σ use i,F,← split_count I f σ _ P B rep,sum_div]
  simp only [ite_div,zero_div]

include use f in
theorem root_map (a : Fin 5) :
    (mix I f e).root a i = CountScore.root (F I f σ i) (σ a) := by
  rw [WordMix.root,CountScore.root,CountScore.mass,use]
  split
  · apply read_map I f σ e use
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  simp

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.root_map
