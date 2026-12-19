module
public import EdgeLayerTransfer
public import EdgeWingLayerCount
@[expose] public section
namespace PC000657.Edge.LayerMix
open Finset CountScore
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {e : Entry} {j : Pos e.key}

theorem fixed (T : FixedTable j) (F : Ω → Count e.key)
    (split : ∀ B, ∑ i, F i B = 9 * T.icount B) (b : Panel)
    (hm : 0 < b.M) (hn : 0 < b.N)
    (ok : ∀ i, FixedTable.verifyUsing (c := e.key) (F i) e.U b = true) :
    FixedTest e b T := by
  have valid := fun i => CountScore.sound (c := e.key) (F i) e.U b (ok i)
  have hz := fun i => (valid i).1
  let μ := mix T F split hz
  let f := fun i => root (c := e.key) (F i)
  let g := fun i => cost (c := e.key) (F i) e.U
  let s := fun i => meanRest e.key (f i)
  let d := fun i => meanRest e.key (g i)
  have roots (a : Fin 5) : μ.E (fun i => f i a) = T.root a := root_eq T F split hz a
  refine ⟨fun a => μ.E (fun i => g i a),μ.E s,μ.E d,?_,?_,?_,?_⟩
  · intro a _
    rw [← μ.const 0]
    exact μ.mono fun i => cost_nonneg (c := e.key) (F i) e.U a
  · have eq := μ.const 0
    have sum (i : Ω) : ∑ a : Rest e.key, (g i a.val - d i) = 0 := mean_zero _ _
    rw [← show μ.E (fun i => ∑ a : Rest e.key, (g i a.val - d i)) = μ.E (fun _ => 0)
          from congrArg μ.E (funext sum)] at eq
    rw [Mix.swap (f := fun a i => g i (a : Rest e.key).val - d i)] at eq
    simpa only [Mix.sub] using eq
  · intro z he
    have sc := μ.score_convex (b.M/1000) (b.V/1000) (b.T/1000) (b.B/1000)
      (b.N/1000) (b.hi/1000) (by positivity) (by positivity) (by positivity)
      (fun i => f i 0) (fun i => f i 1) (fun i => g i 1) d
      (fun a : Rest e.key => fun i => f i a.val - s i)
      (fun a : Rest e.key => fun i => g i a.val - d i) z
    simp only [Mix.sub,roots] at sc
    exact sc.trans ((μ.mono (fun i => (valid i).2 z he)).trans_eq (μ.const _))
  · intro a _ ha
    exact average_le T F split hz e.U a ha

end
end PC000657.Edge.LayerMix
#print axioms PC000657.Edge.LayerMix.fixed
