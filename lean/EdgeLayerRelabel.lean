module
public import EdgeWingLayerBound
@[expose] public section
namespace PC000657.Edge
open Finset Cut

theorem Moments.transport {J : Type} [Fintype J] (τ : Equiv.Perm J) (Z : ℕ) (A B C : ℤ)
    (X Y X' Y' : J → ℤ) (hx : ∀ i, X' (τ i) = X i) (hy : ∀ i, Y' (τ i) = Y i) :
    Moments.collect Z A B C X' Y' = Moments.collect Z A B C X Y := by
  have sx := (Fintype.sum_equiv τ X X' (fun i => (hx i).symm)).symm
  have sy := (Fintype.sum_equiv τ Y Y' (fun i => (hy i).symm)).symm
  simp only [Moments.collect,sx,sy]
  congr 1 <;> symm <;> apply Fintype.sum_equiv τ <;> intro i <;> simp only [hx,hy]

namespace Wing.Layers
abbrev Perm := Equiv.Perm (Fin 5)
abbrev Tab (d : ℕ) := Cut.Table (K d)
variable {d : ℕ}

structure Change (T V : Tab d) (σ : Perm) : Prop where
  zero : σ 0 = 0
  one : σ 1 = 1
  arm : ∀ i a, V.weight i (σ a) = T.weight i a
  absent : ∀ i, V.diag i = 0 ↔ T.diag i = 0
  diag : ∀ i a, σ a ∈ colors (V.diag i) ↔ a ∈ colors (T.diag i)

namespace Change
variable {T V : Tab d} {σ : Perm} (h : Change T V σ)
include h

theorem count (B D : Fin 3 → Fin 5 → Bool) (eq : ∀ i x, D i (σ x) = B i x) :
    V.count D = T.count B := by
  symm
  simp only [Compact.count,FixedTable.message_eq]
  apply Fintype.sum_equiv σ
  intro b
  rw [eq,h.arm]
  congr 1
  apply prod_congr rfl
  intro i _
  apply Fintype.sum_equiv σ
  intro a
  have e : (colors (V.diag i) \ {σ a,σ b}).card = (colors (T.diag i) \ {a,b}).card := by
    apply perm_size σ
    intro x
    simp only [mem_sdiff,h.diag,mem_insert,mem_singleton,EmbeddingLike.apply_eq_iff_eq]
  simp only [eq,h.arm,h.absent,e]

abbrev massOf (T : Tab d) := Cut.mass (c := K d) T
abbrev priceOf (T : Tab d) := Cut.price3 (c := K d) T

theorem mass (a : Color) : massOf V (σ a) = massOf T a := by
  have e (R : Tab d) (x : Color) : massOf R x = R.count (fun _ i => decide (i ≠ x)) := by
    have q := single_eq (c := K d) R (fun _ => x)
    have ok : x ∉ missing (K d).mask := by rw [show missing (K d).mask = ∅ by change missing 0 = ∅; decide]; simp
    rw [massOf,Cut.mass,ite_eq_left ok]
    exact q.symm
  rw [e,e]
  apply h.count
  intro i x
  simp

theorem price (U Z : ℕ) (a : Color) : priceOf V U Z (σ a) = priceOf T U Z a := by
  rw [priceOf,priceOf,← price3_eq (c := K d),← price3_eq (c := K d)]
  funext i x y z
  have bf (s : Cube.Stage) : Cube.before (σ a) s = σ (Cube.before a s) := by cases s <;> simp [Cube.before,h.zero]
  have af (s : Cube.Stage) : Cube.afterStep (σ a) s = σ (Cube.afterStep a s) := by cases s <;> simp [Cube.afterStep,h.zero]
  unfold Cube.charge Cube.price
  dsimp only
  congr 2 <;> apply h.count <;> intro j u <;> simp [bf,af]

theorem rest (a : Color) : a ∈ remaining (K d).mask ↔ σ a ∈ remaining (K d).mask := by
  have no : missing (K d).mask = ∅ := by change missing 0 = ∅; decide
  simp only [remaining,no,mem_filter,other,mem_erase,mem_univ]
  rw [show σ a ≠ 0 ↔ a ≠ 0 by rw [← h.zero,σ.injective.ne_iff,h.zero],
      show σ a ≠ 1 ↔ a ≠ 1 by rw [← h.one,σ.injective.ne_iff,h.one]]
  simp

def costOf (T : Tab d) (U Z : ℕ) (x : Color) : ℤ :=
  (ceilDiv (Cube.edges (priceOf T U Z x)) 300).toNat

theorem stats (U : ℕ) : Cut.stats (c := K d) V U = Cut.stats (c := K d) T U := by
  have expand (R : Tab d) : Cut.stats (c := K d) R U =
      Moments.ofRow (K d) (massOf R) (sum5 (massOf R)) (costOf R U (sum5 (massOf R))) := by
    have e : missing (K d).mask = ∅ := by change missing 0 = ∅; decide
    simp only [Cut.stats,e,notMem_empty,not_false_eq_true,↓reduceIte]
    rfl
  have Z : sum5 (massOf V) = sum5 (massOf T) := by
    rw [sum5_eq,sum5_eq]
    exact (Fintype.sum_equiv σ _ _ (fun i => (h.mass i).symm)).symm
  have cost (i) : costOf V U (sum5 (massOf T)) (σ i) = costOf T U (sum5 (massOf T)) i := by
    rw [costOf,h.price]; rfl
  have a := h.mass 0
  have b := h.mass 1
  have c := cost 1
  rw [h.zero] at a
  rw [h.one] at b c
  rw [expand,expand,Z,Moments.ofRow,Moments.ofRow,a,b,c]
  let τ : Rest (K d) ≃ Rest (K d) := Equiv.subtypeEquiv σ h.rest
  exact Moments.transport τ _ _ _ _ _ _ _ _ (fun i => congrArg Nat.cast (h.mass i.val))
    (fun i => cost i.val)

theorem verify (U : ℕ) : V.verify U = T.verify U := by
  rw [← Cut.stats_eq (c := K d),← Cut.stats_eq (c := K d),h.stats]

end Change
end Wing.Layers
end PC000657.Edge
#print axioms PC000657.Edge.Wing.Layers.Change.verify
