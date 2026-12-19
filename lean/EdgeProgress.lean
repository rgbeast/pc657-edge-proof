module
public import EdgeRemaining
public import EdgePair211
@[expose] public section
namespace PC000657.Edge

def firstActive (e : Entry) := decide (e.key = Pair.key 2 1 1)

theorem first_active_verified (e : Entry) (he : e ∈ activePairs) (hf : firstActive e = true) :
    ∀ b ∈ e.panels, IntegerChecks e b := by
  have hm : e ∈ activePairs.filter firstActive := List.mem_filter.mpr ⟨he,hf⟩
  change e ∈ [⟨Pair.key 2 1 1,154,Pair.p211bs⟩] at hm
  obtain rfl := List.mem_singleton.mp hm
  exact Pair.p211

def pendingPairs := activePairs.filter fun e => !firstActive e

theorem pending_size : pendingPairs.length = 23 := by decide +kernel

theorem pairs_pending (two : pendingPairs.all Pool.entry = true) : checkArity 2 = true := by
  apply (checkArity_spec _).mpr
  intro e he hk
  by_cases hd : e.key.d = 0
  · exact zeroPairs_verified e he (by simp [zeroPair,hk,hd])
  have hm : e ∈ activePairs := List.mem_filter.mpr ⟨he,by simp [hk,hd]⟩
  by_cases hf : firstActive e = true
  · exact first_active_verified e hm hf
  have hp : e ∈ pendingPairs := List.mem_filter.mpr ⟨hm,by simp [hf]⟩
  exact (entryCheck_spec e).mp (Pool.entry_sound e (List.all_eq_true.mp two e hp))

theorem ssm_pending (two : pendingPairs.all Pool.entry = true) (three : Cube.all = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  ssm_of_two_three (pairs_pending two) (Cube.all_sound three)

end PC000657.Edge
#print axioms PC000657.Edge.first_active_verified
#print axioms PC000657.Edge.ssm_pending
