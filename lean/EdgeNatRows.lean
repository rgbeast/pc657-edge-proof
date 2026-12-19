module
public import EdgeNatBound
@[expose] public section
namespace PC000657.Edge.NatScore

theorem all_sound {α : Type} {xs : List α} {skip : α → Bool}
    {s : α → Moments} {bs : List Panel}
    (pass : xs.all (fun x => skip x || bs.all (good (s x))) = true) :
    xs.all (fun x => skip x || bs.all (s x).good) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.all_eq_true.mp pass x hx
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp_right fun p => List.all_eq_true.mpr fun b hb =>
    good_sound _ b (List.all_eq_true.mp p b hb)

end PC000657.Edge.NatScore
#print axioms PC000657.Edge.NatScore.all_sound
