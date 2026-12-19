module
public import EdgeIndex
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey} {j : Pos c}

def outerPos (j : Pos c) := (univ : Finset (Pos c)).erase j

def incidence (j i : Pos c) :=
  if i = j then ∑ k ∈ outerPos j, c.side k else c.side i

structure FixedTable (j : Pos c) where
  masks : Pos c → List (Fin 32)
  diag : Pos c → Fin 32
  arm : ∀ i, CodeOK (3-incidence j i) (c.deg i-incidence j i) (masks i)
  center : diag j = 0
  edge : ∀ i, i ≠ j →
    (c.side i = 0 ∧ diag i = 0) ∨ (c.side i = 1 ∧ (colors (diag i)).card = 3)

namespace FixedTable
variable (T : FixedTable j)

def count (B : Pos c → Fin 5 → Prop) :=
  ∑ b, (if B j b then codeWeight (T.masks j) b else 0) *
    ∏ i ∈ outerPos j, ∑ a, if B i a then codeWeight (T.masks i) a *
      (if T.diag i = 0 then 1 else binary (colors (T.diag i)) a b) else 0

def mass (a : Fin 5) :=
  if a ∉ missing c.mask then T.count (fun _ x => x ≠ a) else 0
def total := ∑ a, T.mass a
def root (a : Fin 5) := T.mass a / T.total

end FixedTable

namespace Indexing
variable (I : Indexing v c)

theorem outer_iff (i : Pos c) :
    I.atPos i ∈ wings (I.atPos I.mid) ↔ i ∈ outerPos I.mid := by
  simp [wing_mem,outerPos]

theorem incidence_eq (i : Pos c) :
    sharedCount (I.atPos I.mid) (I.atPos i) = incidence I.mid i := by
  simp only [sharedCount,incidence,EmbeddingLike.apply_eq_iff_eq]
  split
  · symm
    apply sum_bij (fun k _ => I.atPos k)
    · exact fun k hk => (I.outer_iff k).mpr hk
    · exact fun _ _ _ _ eq => I.atPos.injective eq
    · intro x hx
      obtain ⟨k,rfl⟩ := I.atPos.surjective x
      exact ⟨k,(I.outer_iff k).mp hx,rfl⟩
    exact fun k hk => (I.side k (mem_erase.mp hk).1).symm
  · exact I.side i ‹_›

variable (T : ArmTable (I.atPos I.mid))

def fixed : FixedTable I.mid where
  masks i := T.masks (I.atPos i)
  diag i := T.diag (I.atPos i)
  arm i := by
    have h := T.arm (I.atPos i)
    rw [I.deg,I.incidence_eq] at h
    exact h
  center := T.center
  edge i ne := by
    have h := T.edge (I.atPos i) (fun e => ne (I.atPos.injective e))
    rw [I.side i ne] at h
    exact h

theorem fixed_count (B : Kid v → Fin 5 → Prop) :
    (I.fixed T).count (fun i => B (I.atPos i)) = T.count B := by
  unfold FixedTable.count ArmTable.count
  apply sum_congr rfl
  intro b _
  refine congrArg (fun r : ℝ => (if B (I.atPos I.mid) b then
    codeWeight (T.masks (I.atPos I.mid)) b else 0) * r) ?_
  apply prod_bij (fun i _ => I.atPos i)
  · exact fun i hi => (I.outer_iff i).mpr hi
  · exact fun _ _ _ _ eq => I.atPos.injective eq
  · intro x hx
    obtain ⟨i,rfl⟩ := I.atPos.surjective x
    exact ⟨i,(I.outer_iff i).mp hx,rfl⟩
  exact fun _ _ => rfl

theorem fixed_mass (a : Fin 5) : (I.fixed T).mass a = T.mass c.mask a := by
  unfold FixedTable.mass ArmTable.mass
  split
  · exact I.fixed_count T (fun _ x => x ≠ a)
  rfl

theorem fixed_total : (I.fixed T).total = T.total c.mask :=
  sum_congr rfl fun a _ => I.fixed_mass T a

theorem fixed_root (a : Fin 5) : (I.fixed T).root a = T.root c.mask a := by
  rw [FixedTable.root,ArmTable.root,I.fixed_mass,I.fixed_total]

end Indexing
end
end PC000657.Edge
#print axioms PC000657.Edge.Indexing.fixed_count
