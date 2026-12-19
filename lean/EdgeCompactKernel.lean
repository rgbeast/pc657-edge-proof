module
public import EdgeCompact
public import EdgeKernel
@[expose] public section
namespace PC000657.Edge.Compact

def entry (e : Entry) :=
  (List.finRange e.key.k).all fun j =>
    if j.val = (if e.key.k = 1 then 0 else 1) then
      check (c := e.key) j e.U e.panels
    else true

theorem entry_eq (e : Entry) : entry e = entryCheck e := by
  apply Bool.eq_iff_iff.mpr
  rw [entryCheck_spec,entry,List.all_eq_true]
  constructor
  · intro h b hb j hj
    have t := h j (List.mem_finRange _)
    rw [ite_eq_left hj,check_spec] at t
    exact t b hb
  intro h j _
  by_cases hj : j.val = (if e.key.k = 1 then 0 else 1)
  · rw [ite_eq_left hj,check_spec]
    exact fun b hb => h b hb j hj
  rw [ite_eq_right hj]

def arity (k : ℕ) := (book.filter (fun e => e.key.k == k)).all entry

theorem arity_eq (k : ℕ) : arity k = checkArity k := by
  rw [arity,funext entry_eq,checkArity]

theorem joint (two : arity 2 = true) (three : arity 3 = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) := by
  rw [arity_eq] at two three
  exact joint_of_two_three two three

end PC000657.Edge.Compact
#print axioms PC000657.Edge.Compact.joint
