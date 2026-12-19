module
public import EdgeRetainRead
@[expose] public section
namespace PC000657.Edge.Retain
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (R : Plan v) (star : Star (I 1)) (σ : Perm)

abbrev Id (R : Plan v) (p : Pins L) (I : Ix v) := Fin (Fintype.card (Row R p (I 1)))

def F (T : Cut.Table K) : CountScore.Count K := T.count
def mix (e : AtEdge v y p q) := (raw R p q star).toMix e

variable (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (i : Id R p I) (T : Cut.Table K) (h : Rep I R σ (c := K) (index R p (I 1) i) T)

include use h in
theorem total_map :
    rootTotal p q v (data R (index R p (I 1) i)) = (CountScore.total (F T) : ℝ) := by
  rw [CountScore.total,Nat.cast_sum,rootTotal]
  apply Fintype.sum_equiv σ
  intro c
  simp only [CountScore.mass,use,Nat.cast_ite,Nat.cast_zero]
  split
  · apply split_count I R σ _ T h
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  rfl

include use h in
theorem read_map (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ j, B j (σ (x (I j))) = true) :
    (mix I R star e).read P i = (F T B : ℝ) / CountScore.total (F T) := by
  change (∑ x, if P x then data R (index R p (I 1) i) x /
    rootTotal p q v (data R (index R p (I 1) i)) else 0) = _
  rw [← total_map I R σ use i T h,F,← split_count I R σ _ T h P B rep,sum_div]
  simp only [ite_div,zero_div]

include use h in
theorem root_map (a : Fin 5) :
    (mix I R star e).root a i = CountScore.root (F T) (σ a) := by
  rw [WordMix.root,CountScore.root,CountScore.mass,use]
  split
  · apply read_map I R star σ e use i T h
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  simp

end
end PC000657.Edge.Retain
#print axioms PC000657.Edge.Retain.root_map
