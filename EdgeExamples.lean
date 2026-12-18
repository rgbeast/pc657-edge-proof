import EdgeVerify

-- Kernel regression tests for the integer evaluator. Each example uses the
-- first panel of the indicated entry, with no floating point or native code.
namespace PC000657.Edge.Examples

def singleKey : CaseKey := ⟨1,16,0,0,1,0,0⟩
def singleRow : FixedTable (c := singleKey) (0 : Fin 1) where
  masks _ := [1,1,3]
  diag _ := 0
  arm i := by
    change Fin 1 at i
    fin_cases i
    unfold CodeOK
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  center := rfl
  edge i ne := (ne (Subsingleton.elim (α := Fin 1) _ _)).elim

def singlePanel : Panel := ⟨0,1000,10000,1000,0,2000,10000⟩

theorem singleton_check : singleRow.passes 140 singlePanel :=
  singleRow.verify_sound _ _ (by decide +kernel)

def tripleKey : CaseKey := ⟨3,0,1,1,3,3,3⟩
def tripleRow : FixedTable (c := tripleKey) (1 : Fin 3) where
  masks i := if i.val = 1 then [3] else [3,3]
  diag i := if i.val = 1 then 0 else 7
  arm i := by
    change Fin 3 at i
    fin_cases i <;> unfold CodeOK <;> refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  center := rfl
  edge i _ := by
    change Fin 3 at i
    fin_cases i <;> first | contradiction | decide +kernel

def triplePanel : Panel := ⟨0,31,75171,-10766,36474,-5056,10002⟩

set_option maxHeartbeats 5000000 in
theorem triple_check : tripleRow.passes 170 triplePanel :=
  tripleRow.verify_sound _ _ (by decide +kernel)

-- Retain a positive denominator and valid interval but spoil the score.
theorem reject_bad_score : singleRow.verify 140 {singlePanel with V := 100000} = false :=
  by decide +kernel

#print axioms singleton_check
#print axioms triple_check
#print axioms reject_bad_score
end PC000657.Edge.Examples
