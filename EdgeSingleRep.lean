module
public import EdgeSingleOrder
public import EdgeRetainMap
@[expose] public section
namespace PC000657.Edge.OneDiag
open Finset Fiber Retain
open Private (bit bit_eq)
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p : Pins L}
variable (I : Ix v) (f : Frame I) {g : Site v} (hg : g ∈ own (I 0))
variable (r : Row (plan I hg) p (I 1)) (σ : Perm)

def asTable (T : Cut.Table D) : Cut.Table K where
  weight := T.weight
  diag := T.diag

theorem represent : Rep I (plan I hg) σ (c := K) r (asTable (packed I f hg r σ)) := by
  constructor
  · intro i a
    have n : (rightSet I hg r).card = 2 := private_list _ _ _ hg
    have e : unary (rightSet I hg r) a = ((2 - bit (Bm I hg r σ) (σ a) : ℕ) : ℝ) := by
      rw [unary,sdiff_singleton_eq_erase,Linked.erase_size,n,Bm,bit_eq]
    change Fin 3 at i
    fin_cases i
    · change ((bit (Lm I hg r σ) (σ a) * (2-bit (Bm I hg r σ) (σ a)) : ℕ) : ℝ) =
        localValue I (plan I hg) r (I 0) a
      rw [Nat.cast_mul,← e]
      simp [Lm,bit_eq,localValue,factorAt,plan,rightSet]
    · change (bit (Tm I hg r σ) (σ a) : ℝ) = localValue I (plan I hg) r (I 1) a
      simp [Tm,bit_eq,localValue,factorAt,plan]
    change (bit (Rm I hg r σ) (σ a) : ℝ) = localValue I (plan I hg) r (I 2) a
    simp [Rm,bit_eq,localValue,factorAt,plan]
  intro i ne a b
  fin_cases i
  · have hl := (diag_exists I hg r 0 (by decide) f.left).choose_spec
    have nz : Am I f hg r σ ≠ 0 := by
      intro e
      have h : (colors (Am I f hg r σ)).card = 3 := (mask_size σ _).trans hl.1
      rw [e] at h
      revert h
      decide
    change ((if Am I f hg r σ = 0 then 1 else (colors (Am I f hg r σ) \ {σ a,σ b}).card : ℕ) : ℝ) =
      diagonalWeight _ (I 0) (I 1) a b
    rw [ite_eq_right nz,hl.2]
    exact binary_mask σ (leftSet I f hg r) a b
  · exact (ne rfl).elim
  change ((1 : ℕ) : ℝ) = diagonalWeight (minimalOf r.1) (I 2) (I 1) a b
  rcases diagonal_forms (minimalOf r.1) (I 2) (I 1) (I.injective.ne (by decide)) with z|z
  · rw [z.2]
    exact Nat.cast_one
  have := f.right
  omega

theorem verified (U : ℕ) (bs : List Panel) (pass : check U bs = true)
    (ok : Private.sorted (code I f hg r σ) = true) (b : Panel) (hb : b ∈ bs) :
    FixedTable.verifyUsing (c := D) (F (asTable (packed I f hg r σ))) U b = true := by
  have h := packed_pass I f hg r σ ok U bs pass b hb
  rw [Cut.stats_eq] at h
  exact h

end
end PC000657.Edge.OneDiag
#print axioms PC000657.Edge.OneDiag.represent
#print axioms PC000657.Edge.OneDiag.verified
