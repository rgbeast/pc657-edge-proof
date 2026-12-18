module
public import EdgeReduction
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {c : CaseKey}

abbrev Pos (c : CaseKey) := Fin c.k

def CaseKey.deg (c : CaseKey) (i : Pos c) :=
  if i.val = 0 then c.d else if i.val = 1 then c.h else c.l

def CaseKey.side (c : CaseKey) (i : Pos c) := if i.val = 0 then c.e else c.f

structure Indexing (v : L) (c : CaseKey) where
  atPos : Pos c ≃ Kid v
  mid : Pos c
  middle : mid.val = if c.k = 1 then 0 else 1
  star : Star (atPos mid)
  deg : ∀ i, branch v (atPos i) = c.deg i
  side : ∀ i, i ≠ mid → link v (atPos i) (atPos mid) = c.side i

theorem index_layout (h : Layout v c) : Nonempty (Indexing v c) := by
  cases h with
  | single m i cover =>
    have bij : Function.Bijective (fun _ : Fin 1 => i) := by
      refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,?_⟩⟩
      have hz := mem_attach (children v) z
      rw [cover,mem_singleton] at hz
      exact hz.symm
    refine ⟨⟨Equiv.ofBijective _ bij,(0 : Fin 1),rfl,star_single i cover,?_,?_⟩⟩
    · intro a
      change Fin 1 at a
      fin_cases a; rfl
    intro a ne
    exact (ne (Subsingleton.elim (α := Fin 1) _ _)).elim
  | pair m i j ij cover =>
    let f : Fin 2 → Kid v := ![i,j]
    have bij : Function.Bijective f := by
      constructor
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [f,ij,Ne.symm ij]
      intro z
      have hz := mem_attach (children v) z
      rw [cover,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    refine ⟨⟨Equiv.ofBijective f bij,(1 : Fin 2),rfl,star_pair i j cover,?_,?_⟩⟩
    · intro a
      change Fin 2 at a
      fin_cases a <;> rfl
    intro a ne
    change Fin 2 at a
    fin_cases a
    · rfl
    exact (ne rfl).elim
  | triple i j k ij ik jk cover opp =>
    let f : Fin 3 → Kid v := ![i,j,k]
    have bij : Function.Bijective f := by
      constructor
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [f,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
      intro z
      have hz := mem_attach (children v) z
      rw [cover,mem_insert,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    refine ⟨⟨Equiv.ofBijective f bij,(1 : Fin 3),rfl,star_triple i j k cover opp,?_,?_⟩⟩
    · intro a
      change Fin 3 at a
      fin_cases a <;> rfl
    intro a ne
    change Fin 3 at a
    fin_cases a
    · rfl
    · exact (ne rfl).elim
    exact flag_symm v k.val j.val

end
end PC000657.Edge
#print axioms PC000657.Edge.index_layout
