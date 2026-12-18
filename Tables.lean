module
public import Suffix
public import KernelTable
@[expose] public section
namespace PC000657.Tables
open Finset Envelope
open Balance (ways pool)
def table (full : Bool) (d t b : C) (p i x : W) : ℤ :=
  if allowedOutput full t b i x then (ways 0 d p.1 p.2 x.1 x.2 : ℤ) else 0

@[simp] lemma read_build {α : Type} (f : W → α) : read (build f) = f := by
  funext x
  simp [read,build]

lemma sum5_eq (f : C → ℤ) : sum5 f = ∑ i, f i := by
  have h : (univ : Finset C) = {0,1,2,3,4} := by decide
  rw [h]
  simp [sum5, add_assoc]

lemma total_eq (f : W → ℤ) : total f = ∑ x, f x := by
  simp only [total, sum5_eq, Fintype.sum_prod_type]

lemma fast_eq (d : C) (p x : W) : fast d p x = (ways 0 d p.1 p.2 x.1 x.2 : ℤ) := by
  unfold fast ways Transfer.pairs
  rw [total_eq, sum_boole]
  congr 2
  ext v
  simp [pool, and_assoc, and_comm, and_left_comm]

lemma cached_eq (full : Bool) (d t b : C) (p : W) :
    atRow (cached full d t b p) = table full d t b p := by
  funext i x
  simp only [atRow, cached, mask, read_build, fast_eq, table]

noncomputable def realRow (f : W → W → ℤ) (i x : W) : ℝ := f i x

lemma castMass (f : W → W → ℤ) (i : W) :
    (massZ f i : ℝ) = mass (realRow f) i := by
  simp [massZ, total_eq, mass, realRow]

lemma castDefect (f g : W → W → ℤ) (i j : W) :
    (defectZ f g (massZ f) (massZ g) i j : ℝ) =
      defect (realRow f) (realRow g) i j := by
  simp [defectZ, total_eq, castMass, defect, cross, realRow]

lemma translate (f g : W → W → ℤ) (h : checkRows f g (massZ f) (massZ g)) (i : W) :
    ∑ j, (if j = i then defect (realRow f) (realRow g) i j else
      max (defect (realRow f) (realRow g) i j) 0) ≤ 0 := by
  have k := h i.1 i.2
  rw [total_eq] at k
  have t := (Int.cast_le (R := ℝ)).mpr k
  simpa [castDefect] using t
/-- The table criterion implies contraction for all nonnegative mixtures. -/
theorem contraction (cert : valid) (full : Bool) (d t b : C) (p q : W)
    (hd : d = 0 ∨ d = 1) (ht : t ≠ 0) (hb : full = true → b ≠ d)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let f := mix w (realRow (table full d t b p))
    let g := mix w (realRow (table full d t b q))
    0 < ∑ x, f x → 0 < ∑ x, g x →
      (1/2 : ℝ) * ∑ x, |f x / (∑ y, f y) - g x / (∑ y, g y)| ≤ 11/31 := by
  have h := cert full d t b hd ht hb p.1 p.2 q.1 q.2 hp hq
  simp only [check, read_build, cached_eq] at h
  exact two_row_envelope _ _ (translate _ _ h) w hw

end PC000657.Tables
#print axioms PC000657.Tables.contraction
