module
public import EdgeHybridBound
public import EdgeLayerRename
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Hybrid
open Pool
open Private (M bit)

def stable (t : Tree) :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => (List.finRange 5).all fun k =>
    !(decide (2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)) ||
    t.values.all fun y =>
      let f : Fin 5 → Fin 5 := ![0,1,i,j,k]
      let w := fun a => unpack y (f a)
      t.contains (pack w) && (List.finRange 5).all fun a => unpack (pack w) a == w a

set_option maxHeartbeats 10000000 in
theorem stable_both : stable pool11 = true ∧ stable pool22 = true := by decide +kernel

theorem relabel {t : Tree} (ht : stable t = true) {y : ℕ} (hy : y ∈ t.values)
    (σ : Perm) (z : σ 0 = 0) (o : σ 1 = 1) :
    ∃ v ∈ t.values, ∀ i, unpack v (σ i) = unpack y i := by
  let τ := σ.symm
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht
    (τ 2) (List.mem_finRange _)) (τ 3) (List.mem_finRange _)) (τ 4) (List.mem_finRange _)
  have a : τ 0 = 0 := σ.symm_apply_eq.mpr z.symm
  have b : τ 1 = 1 := σ.symm_apply_eq.mpr o.symm
  have q (i : Fin 5) (hi : 2 ≤ i) : 2 ≤ τ i := by
    have h₀ := τ.injective.ne (show i ≠ 0 by omega)
    have h₁ := τ.injective.ne (show i ≠ 1 by omega)
    omega
  have d : 2 ≤ τ 2 ∧ 2 ≤ τ 3 ∧ 2 ≤ τ 4 ∧ τ 2 ≠ τ 3 ∧ τ 2 ≠ τ 4 ∧ τ 3 ≠ τ 4 :=
    ⟨q _ le_rfl,q _ (by decide),q _ (by decide),τ.injective.ne (by decide),
      τ.injective.ne (by decide),τ.injective.ne (by decide)⟩
  rw [decide_eq_true d,Bool.not_true,Bool.false_or] at h
  have f : (![0,1,τ 2,τ 3,τ 4] : Fin 5 → Fin 5) = τ := by
    funext i
    fin_cases i
    · exact a.symm
    · exact b.symm
    all_goals rfl
  have v := List.all_eq_true.mp h y hy
  dsimp only at v
  rw [f] at v
  obtain ⟨mem,eq⟩ := Bool.and_eq_true_iff.mp v
  refine ⟨_,Tree.mem mem,fun i => ?_⟩
  exact (eq_of_beq (List.all_eq_true.mp eq (σ i) (List.mem_finRange _))).trans
    (congrArg (unpack y) (σ.symm_apply_apply i))

theorem possible_ren {s : M} {x v : ℕ} (σ : Perm) (e : ∀ i, unpack v (σ i) = unpack x i)
    (h : possible s x = true) : possible (ren σ s) v = true := by
  apply List.all_eq_true.mpr
  intro j _
  obtain ⟨i,rfl⟩ := σ.surjective j
  simp only [e,bit_ren]
  exact List.all_eq_true.mp h i (List.mem_finRange _)

end PC000657.Edge.Wing.Layers.Hybrid
#print axioms PC000657.Edge.Wing.Layers.Hybrid.relabel
