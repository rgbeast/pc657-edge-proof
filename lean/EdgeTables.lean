module
public import EdgeCodes
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

def sharedCount (j i : Kid v) :=
  if i = j then ∑ k ∈ wings j, link v k j else link v i j

theorem shared_count {j : Kid v} (star : Star j) (i : Kid v) :
    (own i).card + sharedCount j i = branch v i := by
  unfold sharedCount
  split
  · subst i; exact hub_count star
  · rename_i h; exact wing_count star i h

structure ArmTable (j : Kid v) where
  masks : Kid v → List (Fin 32)
  diag : Kid v → Fin 32
  arm : ∀ i, CodeOK (3-sharedCount j i) (branch v i-sharedCount j i) (masks i)
  center : diag j = 0
  edge : ∀ i, i ≠ j →
    (link v i j = 0 ∧ diag i = 0) ∨ (link v i j = 1 ∧ (colors (diag i)).card = 3)

namespace ArmTable
variable {j : Kid v} (T : ArmTable j)

def W (i : Kid v) (b a : Fin 5) :=
  codeWeight (T.masks i) a *
    (if T.diag i = 0 then 1 else binary (colors (T.diag i)) a b)

def count (B : Kid v → Fin 5 → Prop) :=
  ∑ b, (if B j b then codeWeight (T.masks j) b else 0) *
    ∏ i ∈ wings j, ∑ a, if B i a then T.W i b a else 0

theorem represent (p : Pins L) (A : Minimal v) (star : Star j) (σ : Equiv.Perm (Fin 5)) :
    ∃ T : ArmTable j, ∀ B : Kid v → Fin 5 → Prop,
      starSum p A j B = T.count (fun i a => B i (σ.symm a)) := by
  choose ms valid weight using fun i => arm_code p A i σ (shared_count star i)
  have diags (i : Kid v) : ∃ m : Fin 32, (i = j → m = 0) ∧
      (i ≠ j → (link v i j = 0 ∧ m = 0) ∨ (link v i j = 1 ∧ (colors m).card = 3)) ∧
      (i ≠ j → ∀ a b, (if m = 0 then 1 else binary (colors m) (σ a) (σ b)) =
        diagonalWeight A i j a b) := by
    by_cases e : i = j
    · exact ⟨0,fun _ => rfl,fun h => (h e).elim,fun h => (h e).elim⟩
    obtain ⟨m,ok,w⟩ := diagonal_code A i j e σ
    exact ⟨m,fun h => (e h).elim,fun _ => ok,fun _ => w⟩
  choose m zero ok w using diags
  let t : ArmTable j := ⟨ms,m,valid,zero j rfl,ok⟩
  refine ⟨t,fun B => ?_⟩
  unfold starSum count
  apply Fintype.sum_equiv σ
  intro b
  simp only [Equiv.symm_apply_apply,show t.masks = ms from rfl,weight]
  congr 1
  apply prod_congr rfl
  intro i hi
  apply Fintype.sum_equiv σ
  intro a
  have ne := (wing_mem i j).mp hi
  simp only [Equiv.symm_apply_apply,W,t,weight,w i ne,wingWeight]

end ArmTable
end
end PC000657.Edge
#print axioms PC000657.Edge.ArmTable.represent
