module
public import EdgeKeys
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical

theorem swap_preserves (T : Finset (Fin 5)) (a b x : Fin 5) (h : a ∈ T ↔ b ∈ T) :
    Equiv.swap a b x ∈ T ↔ x ∈ T := by
  by_cases ha : x = a
  · rw [ha,Equiv.swap_apply_left]; exact h.symm
  by_cases hb : x = b
  · rw [hb,Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem rename_mask {S T : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b)
    (ha : a ∉ S) (zero : 0 ∉ T) (hb : b ∈ S ↔ 1 ∈ T) (size : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ ∀ x, σ x ∈ T ↔ x ∈ S := by
  obtain ⟨π,eq⟩ := Equiv.Perm.exists_map_finset_eq S T size
  have mem (x : Fin 5) : π x ∈ T ↔ x ∈ S := by
    rw [← eq]
    exact mem_map' π.toEmbedding
  let τ := π.trans (Equiv.swap (π a) 0)
  have fix : τ a = 0 := Equiv.swap_apply_left _ _
  have keep (x : Fin 5) : τ x ∈ T ↔ x ∈ S :=
    (swap_preserves T (π a) 0 (π x) ((mem a).trans (iff_of_false ha zero))).trans (mem x)
  refine ⟨τ.trans (Equiv.swap (τ b) 1),?_,Equiv.swap_apply_left _ _,fun x =>
    (swap_preserves T (τ b) 1 (τ x) ((keep b).trans hb)).trans (keep x)⟩
  change Equiv.swap (τ b) 1 (τ a) = 0
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => ne (τ.injective e)) (by rw [fix]; decide),fix]

def missing (m : ℕ) := univ.filter fun x : Fin 5 => m.testBit x.val

def Labels (S : Finset (Fin 5)) (a b : Fin 5) (m : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ ∀ x, σ x ∈ missing m ↔ x ∈ S

theorem masks_one {S : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b) (ha : a ∉ S)
    (size : S.card = 1) : ∃ m ∈ [16,2], Labels S a b m := by
  by_cases h : b ∈ S
  · exact ⟨2,by decide,rename_mask ne ha (by decide) (iff_of_true h (by decide))
      (size.trans (by decide))⟩
  exact ⟨16,by decide,rename_mask ne ha (by decide) (iff_of_false h (by decide))
    (size.trans (by decide))⟩

theorem masks_two {S : Finset (Fin 5)} {a b : Fin 5} (ne : a ≠ b) (ha : a ∉ S)
    (size : S.card = 2) : ∃ m ∈ [24,18], Labels S a b m := by
  by_cases h : b ∈ S
  · exact ⟨18,by decide,rename_mask ne ha (by decide) (iff_of_true h (by decide))
      (size.trans (by decide))⟩
  exact ⟨24,by decide,rename_mask ne ha (by decide) (iff_of_false h (by decide))
    (size.trans (by decide))⟩

end PC000657.Edge
#print axioms PC000657.Edge.rename_mask
