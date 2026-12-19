module
public import EdgePrivateOrder
@[expose] public section
namespace PC000657.Edge.Private
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {g : Site v} {p q : Pins L} {y : exterior L}
variable (I : Ix v) (hg : g ∈ own (I 0)) (σ : Perm)

def localFactor (r : Row p (I 0) g) (j : Kid v) (a : Fin 5) : ℝ :=
  (if a ∈ selected r j then (1:ℝ) else 0) *
    if j = I 0 then unary (shell r) a else 1

theorem factors (r : Row p (I 0) g) (x : Word v) :
    data r x = ∏ j, localFactor I r j (x j) := by
  simp only [localFactor,prod_mul_distrib,data,value]
  rw [prod_ite_eq' univ (I 0)]
  simp

include hg in
theorem weight_eq (r : Row p (I 0) g) (k : Pos K) (a : Fin 5) :
    (packed I r σ k (σ a) : ℝ) = localFactor I r (I k) a := by
  have h : (shell r).card = 2 := private_list _ _ _ hg
  have e : unary (shell r) a = ((2 - bit (aMask I r σ) (σ a) : ℕ) : ℝ) := by
    rw [unary,sdiff_singleton_eq_erase,Linked.erase_size,h,aMask,bit_eq]
  change Fin 3 at k
  fin_cases k
  · change ((bit (sMask I r σ) (σ a) * (2-bit (aMask I r σ) (σ a)) : ℕ) : ℝ) =
      localFactor I r (I 0) a
    rw [localFactor,ite_eq_left rfl,sMask,bit_eq,Nat.cast_mul,← e]
    simp
  · change (bit (bMask I r σ) (σ a) : ℝ) = localFactor I r (I 1) a
    simp [bMask,bit_eq,localFactor]
  · change (bit (cMask I r σ) (σ a) : ℝ) = localFactor I r (I 2) a
    simp [cMask,bit_eq,localFactor]

include hg in
theorem split_count (r : Row p (I 0) g)
    (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ i, B i (σ (x (I i))) = true) :
    (∑ x, if P x then data r x else 0) = (count (packed I r σ) B : ℝ) := by
  let f := fun (i : Kid v) (a : Fin 5) =>
    if B (I.symm i) (σ a) then localFactor I r i a else 0
  have aux (x : Word v) : (if P x then data r x else 0) = ∏ i, f i (x i) := by
    split
    next h =>
      rw [factors I]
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
  rw [← Fintype.prod_sum,count,Nat.cast_prod]
  symm
  apply Fintype.prod_equiv I
  intro i
  rw [Nat.cast_sum]
  symm
  apply Fintype.sum_equiv σ
  intro a
  simp only [f,I.symm_apply_apply,Nat.cast_ite,Nat.cast_zero,weight_eq I hg σ]

abbrev Id (p : Pins L) (I : Ix v) (g : Site v) := Fin (Fintype.card (Row p (I 0) g))

def F (i : Id p I g) : CountScore.Count K := count (packed I (index p (I 0) g i) σ)
def mix (e : AtEdge v y p q) := (raw p q hg).toMix e

variable (e : AtEdge v y p q)
    (use : ∀ a, usable p q v a ↔ σ a ∉ missing K.mask)
    (i : Id p I g)

include use hg in
theorem total_map :
    rootTotal p q v (data (index p (I 0) g i)) = (CountScore.total (F I σ i) : ℝ) := by
  rw [CountScore.total,Nat.cast_sum,rootTotal]
  apply Fintype.sum_equiv σ
  intro c
  simp only [CountScore.mass,use,Nat.cast_ite,Nat.cast_zero]
  split
  · apply split_count I hg
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  rfl

include use hg in
theorem read_map (P : Word v → Prop) [DecidablePred P] (B : Pos K → Fin 5 → Bool)
    (rep : ∀ x, P x ↔ ∀ j, B j (σ (x (I j))) = true) :
    (mix I hg e).read P i = (F I σ i B : ℝ) / CountScore.total (F I σ i) := by
  change (∑ x, if P x then data (index p (I 0) g i) x /
    rootTotal p q v (data (index p (I 0) g i)) else 0) = _
  rw [← total_map I hg σ use i,F,← split_count I hg σ _ P B rep,sum_div]
  simp only [ite_div,zero_div]

include use hg in
theorem root_map (a : Fin 5) :
    (mix I hg e).root a i = CountScore.root (F I σ i) (σ a) := by
  rw [WordMix.root,CountScore.root,CountScore.mass,use]
  split
  · apply read_map I hg σ e use
    intro x
    simp only [avoids,decide_eq_true_eq,Ne,EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h j => h _,fun h j => by simpa using h (I.symm j)⟩
  simp

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.root_map
