module
public import EdgePalScore
public import EdgePalRows
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

abbrev K : CaseKey := ⟨3,0,0,0,2,2,2⟩
abbrev Ix (v : L) := Pos K ≃ ↥(children v)
abbrev Perm := Equiv.Perm (Fin 5)
abbrev RowId (p : Pins L) (v : L) := Fin (Fintype.card (PalRow p v))

def palCount (D : Pos K → PairSet) : CountScore.Count K := fun B =>
  ∏ i, ∑ a, if B i a then (if a ∈ (D i).val then 1 else 0) else 0

def mapped (I : Ix v) (σ : Perm) (A : Family v) (i : Pos K) : PairSet :=
  ⟨(A (I i)).val.map σ.toEmbedding,by rw [card_map,(A (I i)).property]⟩

theorem pal_factor (I : Ix v) (σ : Perm) (A : Family v)
    (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then indicator A x else 0) = (palCount (mapped I σ A) B : ℝ) := by
  let f := fun (i : ↥(children v)) (a : Fin 5) =>
    if B (I.symm i) (σ a) then (if a ∈ (A i).val then (1:ℝ) else 0) else 0
  have aux (x : Word v) : (if P x then indicator A x else 0) = ∏ i, f i (x i) := by
    split
    next h =>
      apply prod_congr rfl
      intro i _
      have t := (rep x).mp h (I.symm i)
      rw [I.apply_symm_apply] at t
      simp only [f,t,ite_true]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp (mt (rep x).mpr h)
      symm
      exact prod_eq_zero (mem_univ (I i)) (by simp [f,hi])
  simp_rw [aux]
  rw [← Fintype.prod_sum,palCount,Nat.cast_prod]
  symm
  apply Fintype.prod_equiv I
  intro i
  rw [Nat.cast_sum]
  symm
  apply Fintype.sum_equiv σ
  intro a
  simp [f,mapped]

def rowF (I : Ix v) (σ : Perm) (i : RowId p v) :=
  palCount (mapped I σ (family (palIndex p v i)))

def palMix (e : AtEdge v y p q) := (palRaw p q v).toMix e

variable (I : Ix v) (σ : Perm) (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (i : RowId p v)

include use in
theorem total_map :
    rootTotal p q v (indicator (family (palIndex p v i))) = (CountScore.total (rowF I σ i) : ℝ) := by
  rw [CountScore.total,Nat.cast_sum,rootTotal]
  apply Fintype.sum_equiv σ
  intro c
  simp only [CountScore.mass,use,Nat.cast_ite,Nat.cast_zero]
  split
  · apply pal_factor
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  rfl

include use in
theorem read_map (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ j, B j (σ (x (I j))) = true) :
    (palMix e).read P i = (rowF I σ i B : ℝ) / CountScore.total (rowF I σ i) := by
  change (∑ x, if P x then indicator (family (palIndex p v i)) x /
    rootTotal p q v (indicator (family (palIndex p v i))) else 0) = _
  rw [← total_map I σ use i,rowF,← pal_factor I σ _ P B rep,sum_div]
  simp only [ite_div,zero_div]

include use in
theorem root_map (a : Fin 5) :
    (palMix e).root a i = CountScore.root (rowF I σ i) (σ a) := by
  rw [WordMix.root,CountScore.root,CountScore.mass,use]
  split
  · apply read_map I σ e use
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  simp

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.root_map
