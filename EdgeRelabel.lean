module
public import EdgeMessages
@[expose] public section
namespace PC000657.Edge.FixedTable
open Finset
variable {c : CaseKey} {j : Pos c} {T V : FixedTable j} {σ : Equiv.Perm (Fin 5)}

structure Relabel (T V : FixedTable j) (σ : Equiv.Perm (Fin 5)) : Prop where
  zero : σ 0 = 0
  one : σ 1 = 1
  banned : ∀ a, σ a ∈ missing c.mask ↔ a ∈ missing c.mask
  arm : ∀ i a, iarm (V.masks i) (σ a) = iarm (T.masks i) a
  absent : ∀ i, V.diag i = 0 ↔ T.diag i = 0
  diag : ∀ i a, σ a ∈ colors (V.diag i) ↔ a ∈ colors (T.diag i)

namespace Relabel
variable (h : Relabel T V σ)
include h

theorem count (B D : Pos c → Fin 5 → Bool) (eq : ∀ i x, D i (σ x) = B i x) :
    V.icount D = T.icount B := by
  symm
  unfold icount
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

theorem mass (a : Fin 5) : V.imass (σ a) = T.imass a := by
  simp only [imass,h.banned]
  split
  · apply h.count
    intro i x
    simp
  rfl

theorem total : V.itotal = T.itotal :=
  (Fintype.sum_equiv σ T.imass V.imass (fun a => (h.mass a).symm)).symm

theorem switch (π : Orders c) (a : Fin 5) (n : ℕ) (i : Pos c) :
    switchColor π (σ a) n i = σ (switchColor π a n i) := by
  unfold switchColor
  split <;> simp [h.zero]

theorem num (π : Orders c) (a : Fin 5) (n U : ℕ) :
    V.inum π (σ a) n U = T.inum π a n U := by
  have sw (t : ℕ) : V.iswitch π (σ a) t = T.iswitch π a t := by
    apply h.count
    intro i x
    simp [h.switch]
  have co : V.icommon π (σ a) n = T.icommon π a n := by
    apply h.count
    intro i x
    simp [h.switch]
  simp only [inum,co,sw,h.total]

theorem cost (U : ℕ) (a : Fin 5) : V.icost U (σ a) = T.icost U a := by
  simp only [icost,icharge,h.banned,h.num]

theorem rest (a : Fin 5) : a ∈ remaining c.mask ↔ σ a ∈ remaining c.mask := by
  simp only [remaining,mem_filter,h.banned,other,mem_erase,mem_univ]
  rw [show σ a ≠ 0 ↔ a ≠ 0 by rw [← h.zero,σ.injective.ne_iff,h.zero],
      show σ a ≠ 1 ↔ a ≠ 1 by rw [← h.one,σ.injective.ne_iff,h.one]]

theorem score (U : ℕ) (b : Panel) (z : ℕ) : V.value U b z = T.value U b z := by
  let τ : Rest c ≃ Rest c := Equiv.subtypeEquiv σ h.rest
  have eq (x : Rest c) : (τ x).val = σ x.val := rfl
  have X := Fintype.sum_equiv τ (fun a : Rest c => (T.imass a.val : ℤ))
    (fun a => (V.imass a.val : ℤ)) (by intro a; rw [eq,h.mass])
  have Y := Fintype.sum_equiv τ (fun a : Rest c => T.icost U a.val)
    (fun a => V.icost U a.val) (by intro a; rw [eq,h.cost])
  have Z := h.mass 0
  have A := h.mass 1
  have C := h.cost U 1
  rw [h.zero] at Z
  rw [h.one] at A C
  simp only [value,intScore,h.total,Z,A,C,← X,← Y]
  suffices H : (∑ x : Rest c, (b.N * ((Fintype.card (Rest c) : ℤ) * V.imass x.val -
      ∑ a : Rest c, (T.imass a.val : ℤ)) + Fintype.card (Rest c) * V.icost U x.val -
      ∑ a : Rest c, T.icost U a.val)^2) =
      (∑ x : Rest c, (b.N * ((Fintype.card (Rest c) : ℤ) * T.imass x.val -
      ∑ a : Rest c, (T.imass a.val : ℤ)) + Fintype.card (Rest c) * T.icost U x.val -
      ∑ a : Rest c, T.icost U a.val)^2) by rw [H]
  symm
  apply Fintype.sum_equiv τ
  intro x
  rw [eq,h.mass,h.cost]

theorem test (U : ℕ) (b : Panel) : V.verify U b = T.verify U b := by
  apply Bool.eq_iff_iff.mpr
  unfold verify
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [limit,h.total,h.score]

end Relabel
end PC000657.Edge.FixedTable
#print axioms PC000657.Edge.FixedTable.Relabel.test
