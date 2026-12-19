module
public import EdgePrivateRows
public import EdgePrivateTest
public import EdgePalRoute
@[expose] public section
namespace PC000657.Edge.Private
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {g : Site v} {p : Pins L}

theorem sort_three (f : Fin 5 → ℕ) :
    ∃ τ : Perm, τ 0 = 0 ∧ τ 1 = 1 ∧ f (τ 3) ≤ f (τ 2) ∧ f (τ 4) ≤ f (τ 3) := by
  let u : Perm := Equiv.swap 2 3
  let w : Perm := Equiv.swap 3 4
  let t : Perm := Equiv.swap 2 4
  rcases show (f 3 ≤ f 2 ∧ f 4 ≤ f 3) ∨ (f 2 ≤ f 3 ∧ f 4 ≤ f 2) ∨
      (f 4 ≤ f 2 ∧ f 3 ≤ f 4) ∨ (f 3 ≤ f 4 ∧ f 2 ≤ f 3) ∨
      (f 2 ≤ f 4 ∧ f 3 ≤ f 2) ∨ (f 4 ≤ f 3 ∧ f 2 ≤ f 4) by omega with h|h|h|h|h|h
  · exact ⟨Equiv.refl _,rfl,rfl,h⟩
  · exact ⟨u,rfl,rfl,h⟩
  · exact ⟨w,rfl,rfl,h⟩
  · exact ⟨t,rfl,rfl,h⟩
  · exact ⟨u.trans w,rfl,rfl,h⟩
  exact ⟨w.trans u,rfl,rfl,h⟩

variable (I : Ix v) (r : Row p (I 0) g)
def sMask (σ : Perm) := maskOf σ (selected r (I 0))
def aMask (σ : Perm) := maskOf σ (shell r)
def bMask (σ : Perm) := maskOf σ (selected r (I 1))
def cMask (σ : Perm) := maskOf σ (selected r (I 2))

def code (σ : Perm) := column (sMask I r σ) (aMask I r σ) (bMask I r σ) (cMask I r σ)
def packed (σ : Perm) := weights (sMask I r σ) (aMask I r σ) (bMask I r σ) (cMask I r σ)

theorem bit_eq (σ : Perm) (A : Finset (Fin 5)) (x : Fin 5) :
    bit (maskOf σ A) (σ x) = if x ∈ A then 1 else 0 := by
  have h := colors_mem σ A x
  simp only [colors,missing,mem_filter,mem_univ,true_and] at h
  simp only [bit,h]

theorem rename_code {a b : Fin 5} (ne : a ≠ b) :
    ∃ σ : Perm, σ a = 0 ∧ σ b = 1 ∧ sorted (code I r σ) = true := by
  obtain ⟨ρ,z,o,_⟩ := rename_mask (S := ∅) (T := ∅) ne (by simp) (by simp) (by simp) rfl
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := sort_three (code I r ρ)
  let σ := ρ.trans τ.symm
  have eq (j) : code I r σ j = code I r ρ (τ j) := by
    obtain ⟨x,rfl⟩ := σ.surjective j
    have same : τ (σ x) = ρ x := τ.apply_symm_apply _
    simp only [same,code,column,sMask,aMask,bMask,cMask,bit_eq]
  refine ⟨σ,τ.symm_apply_eq.mpr (z.trans h₀.symm),τ.symm_apply_eq.mpr (o.trans h₁.symm),?_⟩
  exact decide_eq_true (by rw [eq,eq 2,eq 4]; exact ⟨h₂,h₃⟩)

theorem valid_masks (hg : g ∈ own (I 0)) (σ : Perm) :
    sMask I r σ ∈ triples ∧ aMask I r σ ∈ pairs ∧ bMask I r σ ∈ pairs ∧ cMask I r σ ∈ pairs := by
  have n (j) : (selected r (I j)).card = extra (I 0) (I j) + 1 :=
    (mem_powersetCard.mp (r.2 (I j)).property).2
  have m : (shell r).card = 2 := private_list _ _ _ hg
  simp only [triples_ok,pairs_ok,sMask,aMask,bMask,cMask,mask_size,n,m,extra,
    EmbeddingLike.apply_eq_iff_eq]
  decide

theorem packed_pass (hg : g ∈ own (I 0)) (σ : Perm) (ok : sorted (code I r σ) = true)
    (h l U : ℕ) (bs : List Panel) (pass : check (Key h l) U bs = true) (b : Panel) (hb : b ∈ bs) :
    FixedTable.verifyUsing (c := Key h l) (count (packed I r σ)) U b = true := by
  obtain ⟨hs,ha,hb',hc⟩ := valid_masks I r hg σ
  have all := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pass _ hs) _ ha) _ hb') _ hc
  change (!sorted (code I r σ) || bs.all (stats (Key h l) (packed I r σ) U).good) = true at all
  rw [ok,Bool.not_true,Bool.false_or,stats_eq] at all
  exact List.all_eq_true.mp all b hb

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.packed_pass
