import EdgeMessages
namespace PC000657.Edge.Examples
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
set_option maxHeartbeats 5000000
set_option Elab.async false
theorem original : tripleRow.verify 170 triplePanel = true := by decide +kernel
theorem factored : tripleRow.factorVerify 170 triplePanel = true := by decide +kernel
theorem reject_score : tripleRow.factorVerify 170 {triplePanel with V := 1000000} = false :=
  by decide +kernel
#print axioms original
#print axioms factored
#print axioms reject_score
end PC000657.Edge.Examples
