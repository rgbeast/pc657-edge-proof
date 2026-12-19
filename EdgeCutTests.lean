import EdgeCut
import EdgePairZero
namespace PC000657.Edge.OrbitTests

def triple : CaseKey := ⟨3,0,1,1,3,3,3⟩
def sample : Compact (c := triple) (1 : Fin 3) where
  weight i := FixedTable.iarm (if i.val = 1 then [3] else [3,3])
  diag i := if i.val = 1 then 0 else 7

def panel : Panel := ⟨0,31,75171,-10766,36474,-5056,10002⟩

set_option maxHeartbeats 5000000
set_option Elab.async false
theorem compressed : Cube.verify triple sample.count 170 panel = true := by decide +kernel
theorem reduced : (Cut.stats (c := triple) sample 170).good panel = true := by decide +kernel
theorem corrupt : (Cut.stats (c := triple) sample 170).good {panel with V := 1000000} = false :=
  by decide +kernel

theorem incomplete : Pool.covers 1 0 (.node 69904 .leaf .leaf) = false := by decide +kernel

theorem unordered : Pair.sorted 2 17 131089 = false := by decide +kernel

end PC000657.Edge.OrbitTests
