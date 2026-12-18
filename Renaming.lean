module
public import Verified
public import Mathlib.Logic.Equiv.Basic
@[expose] public section
namespace PC000657.Tables
open Finset
open Balance (ways pool)

def pairMap (e : Equiv.Perm C) (p : W) : W := (e p.1,e p.2)

lemma renameWays (e : Equiv.Perm C) (c d i j x y : C) :
    ways (e c) (e d) (e i) (e j) (e x) (e y) = ways c d i j x y := by
  unfold ways Transfer.pairs
  symm
  apply card_bij (fun v _ => pairMap e v)
  · intro v h
    simpa [pairMap,pool] using h
  · intro a _ b _ h
    simpa [pairMap,Prod.ext_iff] using h
  · intro v h
    refine ⟨pairMap e.symm v,?_, by simp [pairMap]⟩
    simpa [pool,pairMap,Equiv.symm_apply_eq] using h

lemma normalize (c d : C) : ∃ e : Equiv.Perm C, e c = 0 ∧ (e d = 0 ∨ e d = 1) := by
  let e := Equiv.swap c (0:C)
  have a : e c = 0 := Equiv.swap_apply_left _ _
  by_cases h : e d = 0
  · exact ⟨e,a,Or.inl h⟩
  refine ⟨e.trans (Equiv.swap (e d) (1:C)),?_, Or.inr ?_⟩
  · simp only [Equiv.trans_apply,a]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (by decide)
  · exact Equiv.swap_apply_left _ _

def nextMap (e : Equiv.Perm C) (full : Bool) (i : W) : W :=
  (e i.1,if full then e i.2 else 0)

lemma allowedMap (e : Equiv.Perm C) (full : Bool) (t b : C) (i x : W)
    (hi : full = false → i.2 = 0) :
    allowedOutput full (e t) (e b) (nextMap e full i) (pairMap e x) ↔
      allowedOutput full t b i x := by
  cases full
  · simp [allowedOutput, nextMap, pairMap, hi rfl]
  · simp [allowedOutput, nextMap, pairMap]

noncomputable def weight (c d : C) (p x : W) : ℝ := ways c d p.1 p.2 x.1 x.2

theorem anyCaps (full : Bool) (c d t b : C) (p q : W)
    (ht : t ≠ c) (hb : full = true → b ≠ d)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    {Y T : Type} [Fintype Y] [Fintype T] (word : Y → W) (rest : Y → T) (next : T → W)
    (dummy : ∀ u, full = false → (next u).2 = 0)
    (legal : ∀ y, allowedOutput full t b (next (rest y)) (word y))
    (unique : ∀ y z, word y = word z → rest y = rest z → y = z)
    (extend : ∀ u x, allowedOutput full t b (next u) x → ∃ y, word y = x ∧ rest y = u)
    (fp : 0 < ∑ y, weight c d p (word y)) (fq : 0 < ∑ y, weight c d q (word y)) :
    (1/2 : ℝ) * ∑ y, |weight c d p (word y) / (∑ z, weight c d p (word z)) -
      weight c d q (word y) / (∑ z, weight c d q (word z))| ≤ 11/31 := by
  obtain ⟨e,hc,hd⟩ := normalize c d
  have inj : Function.Injective (pairMap e) := by
    intro x y h
    simpa [pairMap,Prod.ext_iff] using h
  have ex (u : T) (x : W)
      (hx : allowedOutput full (e t) (e b) (nextMap e full (next u)) x) :
      ∃ y, pairMap e (word y) = x ∧ rest y = u := by
    have eq : pairMap e (pairMap e.symm x) = x := by simp [pairMap]
    rw [← eq,allowedMap _ _ _ _ _ _ (dummy u)] at hx
    obtain ⟨y,h1,h2⟩ := extend u _ hx
    exact ⟨y,h1 ▸ eq,h2⟩
  have cnt (a x : W) : count (e d) (pairMap e a) (pairMap e x) = weight c d a x := by
    unfold count weight
    simp only [pairMap,← hc,renameWays]
  have k := complete_suffix full (e d) (e t) (e b) (pairMap e p) (pairMap e q)
    hd (hc ▸ e.injective.ne ht) (fun h => e.injective.ne (hb h))
    (e.injective.ne hp) (e.injective.ne hq) (fun y => pairMap e (word y)) rest
    (fun u => nextMap e full (next u))
    (fun y => (allowedMap _ _ _ _ _ _ (dummy _)).mpr (legal y))
    (fun y z hw => unique y z (inj hw)) ex
  simp only [cnt] at k
  exact k fp fq
end PC000657.Tables
#print axioms PC000657.Tables.anyCaps
