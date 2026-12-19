module
public import EdgeWingPrune
@[expose] public section
namespace PC000657.Edge.Wing
open Pool

def live : List ℕ :=
  [70724,74308,74788,74818,82964,82978,83009,139812,139842,140308,140322,
   140353,148498,148513,279569]

-- The most significant column digit is independent of the middle and left arms.
theorem live_eq :
    pool22.values.filter (fun z => Private.triples.any fun b => Private.sorted (digit z b)) =
      live := by decide +kernel

theorem live_sound {h U : ℕ} {bs : List Panel} {t : Tree}
    (pass : live.all (fun z => Private.triples.all (right h U bs t z)) = true) :
    fast h U bs t = true := by
  rw [← live_eq] at pass
  apply List.all_eq_true.mpr
  intro z hz
  apply List.all_eq_true.mpr
  intro b hb
  by_cases s : Private.sorted (digit z b) = true
  · have m : z ∈ pool22.values.filter (fun u => Private.triples.any fun v => Private.sorted (digit u v)) :=
      List.mem_filter.mpr ⟨hz,List.any_eq_true.mpr ⟨b,hb,s⟩⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp pass z m) b hb
  simp [right,s]

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.live_sound
