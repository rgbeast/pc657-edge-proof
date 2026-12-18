module
public import EdgeAverage
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section

/-- Only the key and the panel occur here. No lattice region, pin map or schedule is supplied. -/
def FixedTest (e : Entry) (b : Panel) {j : Pos e.key} (T : FixedTable j) : Prop :=
  let m := e.key.mask
  ∃ (C : Fin 5 → ℝ) (s d : ℝ),
    (∀ a ∈ remaining m, 0 ≤ C a) ∧
    (∑ a : ↥(remaining m), (C a.val - d)) = 0 ∧
    (∀ z : ℝ, z = b.lo/1000 ∨ z = b.hi/1000 →
      Mix.score (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000) (b.N/1000) (b.hi/1000)
        (T.root 0) (T.root 1) (C 1) d
        (fun a : ↥(remaining m) => T.root a.val - s)
        (fun a : ↥(remaining m) => C a.val - d) z ≤ -1/125) ∧
    (∀ a, a ≠ 0 → a ∉ missing m → T.average (e.U/100) a ≤ C a)

def FixedBound (e : Entry) (b : Panel) : Prop :=
  ∀ j : Pos e.key, j.val = (if e.key.k = 1 then 0 else 1) →
    ∀ T : FixedTable j, FixedTest e b T

theorem tables_of_fixed {e : Entry} {b : Panel} (test : FixedBound e b) : TableBound e b := by
  intro L v layout
  obtain ⟨I⟩ := index_layout layout
  refine ⟨_,I.star,_,uniformOrders e.key,I.schedules,fun T => ?_⟩
  have h := test I.mid I.middle (I.fixed T)
  simp only [FixedTest,I.fixed_root,I.average_eq] at h
  exact h

theorem joint_of_fixed (tests : ∀ e ∈ book, ∀ b ∈ e.panels, FixedBound e b) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_tables fun e he b hb => tables_of_fixed (tests e he b hb)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_fixed
