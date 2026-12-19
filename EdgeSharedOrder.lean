module
public import EdgeSharedRows
public import EdgeSharedTest
public import EdgePrivateOrder
@[expose] public section
namespace PC000657.Edge.Shared
open Finset Fiber
open Private (M bit bit_eq sorted)
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p : Pins L}

structure Frame (I : Ix v) : Prop where
  star : Star (I 1)
  left : link v (I 0) (I 1) = 1
  right : link v (I 2) (I 1) = 1

theorem wings_eq (I : Ix v) : wings (I 1) = {I 0,I 2} := by
  ext x
  obtain ⟨i,rfl⟩ := I.surjective x
  simp only [wing_mem,mem_insert,mem_singleton,Ne,EmbeddingLike.apply_eq_iff_eq]
  change Fin 3 at i
  fin_cases i <;> decide

variable (I : Ix v) (f : Frame I) (r : Row p (I 1))

theorem diag_exists (i : Pos Fiber.K) (ne : i ≠ 1) (h : link v (I i) (I 1) = 1) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∀ a b,
      diagonalWeight (minimalOf r.1) (I i) (I 1) a b = binary S a b := by
  rcases diagonal_forms (minimalOf r.1) (I i) (I 1) (I.injective.ne ne) with e|e
  · omega
  exact e.2

def leftSet := (diag_exists I r 0 (by decide) f.left).choose
def rightSet := (diag_exists I r 2 (by decide) f.right).choose
def Lm (σ : Perm) := maskOf σ (selected r (I 0))
def Tm (σ : Perm) := maskOf σ (selected r (I 1))
def Rm (σ : Perm) := maskOf σ (selected r (I 2))
def Am (σ : Perm) := maskOf σ (leftSet I f r)
def Bm (σ : Perm) := maskOf σ (rightSet I f r)
def code (σ : Perm) := column (Lm I r σ) (Tm I r σ) (Rm I r σ) (Am I f r σ) (Bm I f r σ)
def packed (σ : Perm) := table (Lm I r σ) (Tm I r σ) (Rm I r σ) (Am I f r σ) (Bm I f r σ)

theorem rename_code {a b : Fin 5} (ne : a ≠ b) :
    ∃ σ : Perm, σ a = 0 ∧ σ b = 1 ∧ sorted (code I f r σ) = true := by
  obtain ⟨ρ,z,o,_⟩ := rename_mask (S := ∅) (T := ∅) ne (by simp) (by simp) (by simp) rfl
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := Private.sort_three (code I f r ρ)
  let σ := ρ.trans τ.symm
  have eq (j) : code I f r σ j = code I f r ρ (τ j) := by
    obtain ⟨x,rfl⟩ := σ.surjective j
    have same : τ (σ x) = ρ x := τ.apply_symm_apply _
    simp only [same,code,column,Private.column,Lm,Tm,Rm,Am,Bm,bit_eq]
  refine ⟨σ,τ.symm_apply_eq.mpr (z.trans h₀.symm),τ.symm_apply_eq.mpr (o.trans h₁.symm),?_⟩
  exact decide_eq_true (by rw [eq,eq 2,eq 4]; exact ⟨h₂,h₃⟩)

theorem valid_masks (σ : Perm) :
    Lm I r σ ∈ Private.triples ∧ Tm I r σ ∈ fours ∧ Rm I r σ ∈ Private.triples ∧
    Am I f r σ ∈ Private.triples ∧ Bm I f r σ ∈ Private.triples := by
  have n (i) : (selected r (I i)).card = sharedCount (I 1) (I i) + 1 + 1 :=
    (mem_powersetCard.mp (r.2 (I i)).2.property).2
  have a : (leftSet I f r).card = 3 := (diag_exists I r 0 (by decide) f.left).choose_spec.1
  have b : (rightSet I f r).card = 3 := (diag_exists I r 2 (by decide) f.right).choose_spec.1
  have d : I 0 ≠ I 2 := I.injective.ne (by decide)
  simp [Private.triples_ok,fours_ok,Lm,Tm,Rm,Am,Bm,mask_size,a,b,n,sharedCount,
    wings_eq,d,f.left,f.right]

theorem packed_pass (σ : Perm) (ok : sorted (code I f r σ) = true)
    (U : ℕ) (bs : List Panel) (pass : check U bs = true) (b : Panel) (hb : b ∈ bs) :
    (stats (packed I f r σ) U).good b = true := by
  obtain ⟨hl,ht,hr,ha,hb'⟩ := valid_masks I f r σ
  have all := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pass _ hl) _ ht) _ hr) _ ha) _ hb'
  change (!sorted (code I f r σ) || bs.all (stats (packed I f r σ) U).good) = true at all
  rw [ok,Bool.not_true,Bool.false_or] at all
  exact List.all_eq_true.mp all b hb

end
end PC000657.Edge.Shared
#print axioms PC000657.Edge.Shared.packed_pass
