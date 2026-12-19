module
public import EdgeFrontier
public import EdgeDense
public import EdgePrivate321
@[expose] public section
namespace PC000657.Edge

theorem dense_count : denseTriples.length = 7 := by decide +kernel

theorem pairs_complete : checkArity 2 = true := by
  apply frontier_sound
  have e : frontier = [] := by simpa using frontier_size
  rw [e]
  rfl

theorem ssm_dense (three : denseTriples.all Cut.entry = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  ⟨_,_,by norm_num,div_pos (Real.log_pos (by norm_num)) (by norm_num),
    joint_dense ⟨_,_,Private.Child.C321.covered,Private.Child.C321.verified⟩ pairs_complete three⟩

end PC000657.Edge
#print axioms PC000657.Edge.pairs_complete
#print axioms PC000657.Edge.ssm_dense
