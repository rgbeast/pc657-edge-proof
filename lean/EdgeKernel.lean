module
public import EdgeTraverse
public import EdgeSingles
@[expose] public section
namespace PC000657.Edge

theorem check_one : checkArity 1 = true :=
  (checkArity_spec 1).mpr singles_verified

theorem joint_of_two_three (two : checkArity 2 = true) (three : checkArity 3 = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  apply joint_of_branching
  intro e he hk
  have cap : book.all (fun z => decide (z.key.k ≤ 3)) = true := by decide +kernel
  have le : e.key.k ≤ 3 := of_decide_eq_true (List.all_eq_true.mp cap e he)
  rcases show e.key.k = 2 ∨ e.key.k = 3 by omega with h|h
  · exact (checkArity_spec 2).mp two e he h
  exact (checkArity_spec 3).mp three e he h

theorem ssm_of_two_three (two : checkArity 2 = true) (three : checkArity 3 = true) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  ⟨_,_,by norm_num,div_pos (Real.log_pos (by norm_num)) (by norm_num),
    joint_of_two_three two three⟩

end PC000657.Edge
#print axioms PC000657.Edge.check_one
#print axioms PC000657.Edge.joint_of_two_three
#print axioms PC000657.Edge.ssm_of_two_three
