"""Emit proof terms for every ordered triple. All data are checked by Lean."""
from pathlib import Path
masks=[i for i in range(32) if i.bit_count()==2]
data=Path("research/palette_panels.txt").read_text().splitlines()
print("""module
public import EdgeCut
@[expose] public section
namespace PC000657.Edge.PalTest
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

abbrev Mask := Fin 32
def key : CaseKey := ⟨3,0,0,0,2,2,2⟩""")
print('def U : ℕ :=',int(data[0]))
print('def panels : List Panel := [\n  '+',\n  '.join('⟨'+','.join(x.split())+'⟩' for x in data[1:])+']')
print('def masks : List Mask := ['+','.join(map(str,masks))+']')
print("""
theorem chain_ok : chain 0 panels = true := by decide +kernel
theorem masks_ok : ∀ i : Mask, i ∈ masks ↔ (colors i).card = 2 := by decide +kernel

def table (x y z : Mask) : Compact (c := key) (1 : Fin 3) where
  weight i a := if (![x,y,z] i).val.testBit a.val then 1 else 0
  diag _ := 0

def good (x y z : Mask) := panels.all (Cut.stats (c := key) (table x y z) U).good
""")
for x in masks:
    for y in masks:
        for j,z in enumerate(masks):
            print(f'theorem t{x}_{y}_{z} : good {x} {y} {z} = true := by decide +kernel')
        print(f'theorem pair{x}_{y} : masks.all (good {x} {y}) = true := by')
        print('  simp only [masks,List.all_cons,List.all_nil,'+','.join(f't{x}_{y}_{z}' for z in masks)+',Bool.true_and]')
    print(f'theorem arm{x} : masks.all (fun y => masks.all (good {x} y)) = true := by')
    print('  change (['+','.join(map(str,masks))+'] : List Mask).all (fun y => masks.all (good '+str(x)+' y)) = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(f'pair{x}_{y}' for y in masks)+',Bool.true_and]')
print('theorem all_ok : masks.all (fun x => masks.all (fun y => masks.all (good x y))) = true := by')
print('  change (['+','.join(map(str,masks))+'] : List Mask).all (fun x => masks.all (fun y => masks.all (good x y))) = true')
print('  simp only [List.all_cons,List.all_nil,'+','.join(f'arm{x}' for x in masks)+',Bool.true_and]')
print("""
end PC000657.Edge.PalTest
#print axioms PC000657.Edge.PalTest.all_ok""")
