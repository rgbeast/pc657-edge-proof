module
public import EdgeCube
public import EdgePair201
public import EdgePair202
public import EdgePair203
public import EdgePair1601
public import EdgePair1602
public import EdgePair1603
@[expose] public section
namespace PC000657.Edge
open Pair

def zeroPair (e : Entry) := e.key.k == 2 && e.key.d == 0

theorem zeroPairs_verified (e : Entry) (he : e ∈ book) (hz : zeroPair e = true) :
    ∀ b ∈ e.panels, IntegerChecks e b := by
  have hm : e ∈ book.filter zeroPair := List.mem_filter.mpr ⟨he,hz⟩
  change e ∈ [⟨Pair.key 16 0 1,154,p1601bs⟩,⟨Pair.key 16 0 2,154,p1602bs⟩,
    ⟨Pair.key 16 0 3,154,p1603bs⟩,⟨Pair.key 2 0 1,154,p201bs⟩,
    ⟨Pair.key 2 0 2,154,p202bs⟩,⟨Pair.key 2 0 3,154,p203bs⟩] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p1601
  · exact p1602
  · exact p1603
  · exact p201
  · exact p202
  · exact p203

def activePairs := book.filter fun e => e.key.k == 2 && e.key.d != 0

theorem active_size : activePairs.length = 24 := by decide +kernel

theorem pairs_left (h : activePairs.all Pool.entry = true) : checkArity 2 = true := by
  apply (checkArity_spec _).mpr
  intro e he hk
  by_cases hd : e.key.d = 0
  · exact zeroPairs_verified e he (by simp [zeroPair,hk,hd])
  have hm : e ∈ activePairs := List.mem_filter.mpr ⟨he,by simp [hk,hd]⟩
  exact (entryCheck_spec e).mp (Pool.entry_sound e (List.all_eq_true.mp h e hm))

theorem joint_remaining (two : activePairs.all Pool.entry = true) (three : Pool.arity 3 = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_two_three (pairs_left two) (Pool.arity_sound 3 three)

theorem ssm_remaining (two : activePairs.all Pool.entry = true) (three : Cube.all = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  ssm_of_two_three (pairs_left two) (Cube.all_sound three)

end PC000657.Edge
#print axioms PC000657.Edge.zeroPairs_verified
#print axioms PC000657.Edge.joint_remaining
#print axioms PC000657.Edge.ssm_remaining
