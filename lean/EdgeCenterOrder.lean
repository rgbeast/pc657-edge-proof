module
public import EdgeRetainRead
public import EdgeCenterTest
public import EdgeSharedTest
public import EdgePrivateOrder
@[expose] public section
namespace PC000657.Edge.Center
open Finset Fiber Retain
open Private (M bit bit_eq sorted)
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {p : Pins L}

variable (I : Ix v) (f : Shared.Frame I) {g : Site v} (hg : g ∈ own (I 1))

def plan : Plan v := fun i =>
  if h : i = I 1 then ⟨{g},mem_powerset.mpr (singleton_subset_iff.mpr (h.symm ▸ hg))⟩
  else ⟨∅,mem_powerset.mpr (empty_subset _)⟩

variable (r : Row (plan I hg) p (I 1))

theorem diag_exists (i : Pos Fiber.K) (ne : i ≠ 1) (h : link v (I i) (I 1) = 1) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∀ a b,
      diagonalWeight (minimalOf r.1) (I i) (I 1) a b = binary S a b := by
  rcases diagonal_forms (minimalOf r.1) (I i) (I 1) (I.injective.ne ne) with e|e
  · omega
  exact e.2

def leftSet := (diag_exists I hg r 0 (by decide) f.left).choose
def rightSet := (diag_exists I hg r 2 (by decide) f.right).choose
def centerSet := (minimalOf r.1 g).val
def Lm (σ : Perm) := maskOf σ (selected (plan I hg) r (I 0))
def Tm (σ : Perm) := maskOf σ (centerSet I hg r)
def Rm (σ : Perm) := maskOf σ (selected (plan I hg) r (I 2))
def Am (σ : Perm) := maskOf σ (leftSet I f hg r)
def Bm (σ : Perm) := maskOf σ (rightSet I f hg r)
def code (σ : Perm) := Shared.column (Lm I hg r σ) (Tm I hg r σ) (Rm I hg r σ) (Am I f hg r σ) (Bm I f hg r σ)
def packed (σ : Perm) := table (Lm I hg r σ) (Tm I hg r σ) (Rm I hg r σ) (Am I f hg r σ) (Bm I f hg r σ)

theorem rename_code {a b : Fin 5} (ne : a ≠ b) :
    ∃ σ : Perm, σ a = 0 ∧ σ b = 1 ∧ sorted (code I f hg r σ) = true := by
  obtain ⟨ρ,z,o,_⟩ := rename_mask (S := ∅) (T := ∅) ne (by simp) (by simp) (by simp) rfl
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := Private.sort_three (code I f hg r ρ)
  let σ := ρ.trans τ.symm
  have eq (j) : code I f hg r σ j = code I f hg r ρ (τ j) := by
    obtain ⟨x,rfl⟩ := σ.surjective j
    have same : τ (σ x) = ρ x := τ.apply_symm_apply _
    simp only [same,code,Shared.column,Private.column,Lm,Tm,Rm,Am,Bm,bit_eq]
  refine ⟨σ,τ.symm_apply_eq.mpr (z.trans h₀.symm),τ.symm_apply_eq.mpr (o.trans h₁.symm),?_⟩
  exact decide_eq_true (by rw [eq,eq 2,eq 4]; exact ⟨h₂,h₃⟩)

theorem valid_masks (σ : Perm) :
    Lm I hg r σ ∈ Private.triples ∧ Tm I hg r σ ∈ Private.pairs ∧
    Rm I hg r σ ∈ Private.triples ∧ Am I f hg r σ ∈ Private.triples ∧
    Bm I f hg r σ ∈ Private.triples := by
  have n (i) : (selected (plan I hg) r (I i)).card = order (plan I hg) (I 1) (I i) + 1 :=
    (mem_powersetCard.mp (r.2 (I i)).2.property).2
  have a : (leftSet I f hg r).card = 3 := (diag_exists I hg r 0 (by decide) f.left).choose_spec.1
  have b : (rightSet I f hg r).card = 3 := (diag_exists I hg r 2 (by decide) f.right).choose_spec.1
  have t : (centerSet I hg r).card = 2 := private_list _ _ _ hg
  simp [Private.triples_ok,Private.pairs_ok,Lm,Tm,Rm,Am,Bm,mask_size,a,b,t,n,
    order,sharedCount,f.left,f.right,plan]

theorem packed_pass (σ : Perm) (ok : sorted (code I f hg r σ) = true)
    (U : Timed.Rates) (bs : List Panel) (pass : check U bs = true) (b : Panel) (hb : b ∈ bs) :
    (Timed.stats D (packed I f hg r σ) U).good b = true := by
  obtain ⟨hl,ht,hr,ha,hb'⟩ := valid_masks I f hg r σ
  have all := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pass _ hl) _ ht) _ hr) _ ha) _ hb'
  change (!sorted (code I f hg r σ) || bs.all (Timed.stats D (packed I f hg r σ) U).good) = true at all
  rw [ok,Bool.not_true,Bool.false_or] at all
  exact List.all_eq_true.mp all b hb

end
end PC000657.Edge.Center
#print axioms PC000657.Edge.Center.packed_pass
