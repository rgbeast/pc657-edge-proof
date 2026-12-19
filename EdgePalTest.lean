module
public import EdgeCut
@[expose] public section
namespace PC000657.Edge.PalTest
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

abbrev Mask := Fin 32
def key : CaseKey := ⟨3,0,0,0,2,2,2⟩
def U : ℕ := 142
def panels : List Panel := [
  ⟨0,15,17217,429,8464,292,7177⟩,
  ⟨15,23,18403,221,9895,202,7177⟩,
  ⟨23,31,18276,260,9810,252,7177⟩,
  ⟨31,38,18161,302,9740,301,7176⟩,
  ⟨38,46,18056,331,9661,346,7177⟩,
  ⟨46,54,17944,370,9584,396,7177⟩,
  ⟨54,62,17835,408,9508,445,7177⟩,
  ⟨62,69,17732,451,9443,494,7176⟩,
  ⟨69,73,17655,496,9409,533,7176⟩,
  ⟨73,77,17603,516,9373,558,7176⟩,
  ⟨77,81,17552,536,9336,584,7176⟩,
  ⟨81,85,17500,556,9300,609,7176⟩,
  ⟨85,89,17449,576,9264,634,7176⟩,
  ⟨89,93,17399,597,9228,660,7177⟩,
  ⟨93,97,17350,617,9192,685,7176⟩,
  ⟨97,101,17300,638,9157,711,7176⟩,
  ⟨101,105,17250,648,9121,731,7177⟩,
  ⟨105,109,17173,641,9148,727,7185⟩,
  ⟨109,113,22186,-254,11881,252,7242⟩,
  ⟨113,117,22149,-269,11879,253,7286⟩,
  ⟨117,121,22109,-284,11874,254,7331⟩,
  ⟨121,125,22153,-312,11901,251,7641⟩,
  ⟨125,132,21304,-196,11456,329,7753⟩,
  ⟨132,136,22060,-353,11888,255,7870⟩,
  ⟨136,140,21727,-316,11735,281,7956⟩,
  ⟨140,148,21798,-362,11755,280,8021⟩,
  ⟨148,156,21913,-422,11836,267,8161⟩,
  ⟨156,163,20738,-262,11313,356,8307⟩,
  ⟨163,171,21751,-470,11803,275,8411⟩,
  ⟨171,179,21657,-493,11782,279,8536⟩,
  ⟨179,187,21560,-516,11761,283,8658⟩,
  ⟨187,194,21490,-502,11742,303,8744⟩,
  ⟨194,202,22665,-708,11950,278,8865⟩,
  ⟨202,218,21688,-656,10590,476,9340⟩,
  ⟨218,234,18344,-239,8315,818,10215⟩,
  ⟨234,250,16788,-50,7521,956,10215⟩,
  ⟨250,265,19494,-404,8817,825,10143⟩,
  ⟨265,281,19411,-318,8717,915,10163⟩,
  ⟨281,312,19353,-270,8503,1040,10200⟩,
  ⟨312,343,17216,95,7311,1307,10214⟩,
  ⟨343,375,29955,1030,25633,4120,10001⟩,
  ⟨375,500,16884,491,60000,30000,10000⟩,
  ⟨500,1000,11372,-11894,5387,30000,10000⟩]
def masks : List Mask := [3,5,6,9,10,12,17,18,20,24]

theorem chain_ok : chain 0 panels = true := by decide +kernel
theorem masks_ok : ∀ i : Mask, i ∈ masks ↔ (colors i).card = 2 := by decide +kernel

def table (x y z : Mask) : Compact (c := key) (1 : Fin 3) where
  weight i a := if (![x,y,z] i).val.testBit a.val then 1 else 0
  diag _ := 0

def good (x y z : Mask) := panels.all (Cut.stats (c := key) (table x y z) U).good

theorem t3_3_3 : good 3 3 3 = true := by decide +kernel
theorem t3_3_5 : good 3 3 5 = true := by decide +kernel
theorem t3_3_6 : good 3 3 6 = true := by decide +kernel
theorem t3_3_9 : good 3 3 9 = true := by decide +kernel
theorem t3_3_10 : good 3 3 10 = true := by decide +kernel
theorem t3_3_12 : good 3 3 12 = true := by decide +kernel
theorem t3_3_17 : good 3 3 17 = true := by decide +kernel
theorem t3_3_18 : good 3 3 18 = true := by decide +kernel
theorem t3_3_20 : good 3 3 20 = true := by decide +kernel
theorem t3_3_24 : good 3 3 24 = true := by decide +kernel
theorem pair3_3 : masks.all (good 3 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_3_3,t3_3_5,t3_3_6,t3_3_9,t3_3_10,t3_3_12,t3_3_17,t3_3_18,t3_3_20,t3_3_24,Bool.true_and]
theorem t3_5_3 : good 3 5 3 = true := by decide +kernel
theorem t3_5_5 : good 3 5 5 = true := by decide +kernel
theorem t3_5_6 : good 3 5 6 = true := by decide +kernel
theorem t3_5_9 : good 3 5 9 = true := by decide +kernel
theorem t3_5_10 : good 3 5 10 = true := by decide +kernel
theorem t3_5_12 : good 3 5 12 = true := by decide +kernel
theorem t3_5_17 : good 3 5 17 = true := by decide +kernel
theorem t3_5_18 : good 3 5 18 = true := by decide +kernel
theorem t3_5_20 : good 3 5 20 = true := by decide +kernel
theorem t3_5_24 : good 3 5 24 = true := by decide +kernel
theorem pair3_5 : masks.all (good 3 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_5_3,t3_5_5,t3_5_6,t3_5_9,t3_5_10,t3_5_12,t3_5_17,t3_5_18,t3_5_20,t3_5_24,Bool.true_and]
theorem t3_6_3 : good 3 6 3 = true := by decide +kernel
theorem t3_6_5 : good 3 6 5 = true := by decide +kernel
theorem t3_6_6 : good 3 6 6 = true := by decide +kernel
theorem t3_6_9 : good 3 6 9 = true := by decide +kernel
theorem t3_6_10 : good 3 6 10 = true := by decide +kernel
theorem t3_6_12 : good 3 6 12 = true := by decide +kernel
theorem t3_6_17 : good 3 6 17 = true := by decide +kernel
theorem t3_6_18 : good 3 6 18 = true := by decide +kernel
theorem t3_6_20 : good 3 6 20 = true := by decide +kernel
theorem t3_6_24 : good 3 6 24 = true := by decide +kernel
theorem pair3_6 : masks.all (good 3 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_6_3,t3_6_5,t3_6_6,t3_6_9,t3_6_10,t3_6_12,t3_6_17,t3_6_18,t3_6_20,t3_6_24,Bool.true_and]
theorem t3_9_3 : good 3 9 3 = true := by decide +kernel
theorem t3_9_5 : good 3 9 5 = true := by decide +kernel
theorem t3_9_6 : good 3 9 6 = true := by decide +kernel
theorem t3_9_9 : good 3 9 9 = true := by decide +kernel
theorem t3_9_10 : good 3 9 10 = true := by decide +kernel
theorem t3_9_12 : good 3 9 12 = true := by decide +kernel
theorem t3_9_17 : good 3 9 17 = true := by decide +kernel
theorem t3_9_18 : good 3 9 18 = true := by decide +kernel
theorem t3_9_20 : good 3 9 20 = true := by decide +kernel
theorem t3_9_24 : good 3 9 24 = true := by decide +kernel
theorem pair3_9 : masks.all (good 3 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_9_3,t3_9_5,t3_9_6,t3_9_9,t3_9_10,t3_9_12,t3_9_17,t3_9_18,t3_9_20,t3_9_24,Bool.true_and]
theorem t3_10_3 : good 3 10 3 = true := by decide +kernel
theorem t3_10_5 : good 3 10 5 = true := by decide +kernel
theorem t3_10_6 : good 3 10 6 = true := by decide +kernel
theorem t3_10_9 : good 3 10 9 = true := by decide +kernel
theorem t3_10_10 : good 3 10 10 = true := by decide +kernel
theorem t3_10_12 : good 3 10 12 = true := by decide +kernel
theorem t3_10_17 : good 3 10 17 = true := by decide +kernel
theorem t3_10_18 : good 3 10 18 = true := by decide +kernel
theorem t3_10_20 : good 3 10 20 = true := by decide +kernel
theorem t3_10_24 : good 3 10 24 = true := by decide +kernel
theorem pair3_10 : masks.all (good 3 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_10_3,t3_10_5,t3_10_6,t3_10_9,t3_10_10,t3_10_12,t3_10_17,t3_10_18,t3_10_20,t3_10_24,Bool.true_and]
theorem t3_12_3 : good 3 12 3 = true := by decide +kernel
theorem t3_12_5 : good 3 12 5 = true := by decide +kernel
theorem t3_12_6 : good 3 12 6 = true := by decide +kernel
theorem t3_12_9 : good 3 12 9 = true := by decide +kernel
theorem t3_12_10 : good 3 12 10 = true := by decide +kernel
theorem t3_12_12 : good 3 12 12 = true := by decide +kernel
theorem t3_12_17 : good 3 12 17 = true := by decide +kernel
theorem t3_12_18 : good 3 12 18 = true := by decide +kernel
theorem t3_12_20 : good 3 12 20 = true := by decide +kernel
theorem t3_12_24 : good 3 12 24 = true := by decide +kernel
theorem pair3_12 : masks.all (good 3 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_12_3,t3_12_5,t3_12_6,t3_12_9,t3_12_10,t3_12_12,t3_12_17,t3_12_18,t3_12_20,t3_12_24,Bool.true_and]
theorem t3_17_3 : good 3 17 3 = true := by decide +kernel
theorem t3_17_5 : good 3 17 5 = true := by decide +kernel
theorem t3_17_6 : good 3 17 6 = true := by decide +kernel
theorem t3_17_9 : good 3 17 9 = true := by decide +kernel
theorem t3_17_10 : good 3 17 10 = true := by decide +kernel
theorem t3_17_12 : good 3 17 12 = true := by decide +kernel
theorem t3_17_17 : good 3 17 17 = true := by decide +kernel
theorem t3_17_18 : good 3 17 18 = true := by decide +kernel
theorem t3_17_20 : good 3 17 20 = true := by decide +kernel
theorem t3_17_24 : good 3 17 24 = true := by decide +kernel
theorem pair3_17 : masks.all (good 3 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_17_3,t3_17_5,t3_17_6,t3_17_9,t3_17_10,t3_17_12,t3_17_17,t3_17_18,t3_17_20,t3_17_24,Bool.true_and]
theorem t3_18_3 : good 3 18 3 = true := by decide +kernel
theorem t3_18_5 : good 3 18 5 = true := by decide +kernel
theorem t3_18_6 : good 3 18 6 = true := by decide +kernel
theorem t3_18_9 : good 3 18 9 = true := by decide +kernel
theorem t3_18_10 : good 3 18 10 = true := by decide +kernel
theorem t3_18_12 : good 3 18 12 = true := by decide +kernel
theorem t3_18_17 : good 3 18 17 = true := by decide +kernel
theorem t3_18_18 : good 3 18 18 = true := by decide +kernel
theorem t3_18_20 : good 3 18 20 = true := by decide +kernel
theorem t3_18_24 : good 3 18 24 = true := by decide +kernel
theorem pair3_18 : masks.all (good 3 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_18_3,t3_18_5,t3_18_6,t3_18_9,t3_18_10,t3_18_12,t3_18_17,t3_18_18,t3_18_20,t3_18_24,Bool.true_and]
theorem t3_20_3 : good 3 20 3 = true := by decide +kernel
theorem t3_20_5 : good 3 20 5 = true := by decide +kernel
theorem t3_20_6 : good 3 20 6 = true := by decide +kernel
theorem t3_20_9 : good 3 20 9 = true := by decide +kernel
theorem t3_20_10 : good 3 20 10 = true := by decide +kernel
theorem t3_20_12 : good 3 20 12 = true := by decide +kernel
theorem t3_20_17 : good 3 20 17 = true := by decide +kernel
theorem t3_20_18 : good 3 20 18 = true := by decide +kernel
theorem t3_20_20 : good 3 20 20 = true := by decide +kernel
theorem t3_20_24 : good 3 20 24 = true := by decide +kernel
theorem pair3_20 : masks.all (good 3 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_20_3,t3_20_5,t3_20_6,t3_20_9,t3_20_10,t3_20_12,t3_20_17,t3_20_18,t3_20_20,t3_20_24,Bool.true_and]
theorem t3_24_3 : good 3 24 3 = true := by decide +kernel
theorem t3_24_5 : good 3 24 5 = true := by decide +kernel
theorem t3_24_6 : good 3 24 6 = true := by decide +kernel
theorem t3_24_9 : good 3 24 9 = true := by decide +kernel
theorem t3_24_10 : good 3 24 10 = true := by decide +kernel
theorem t3_24_12 : good 3 24 12 = true := by decide +kernel
theorem t3_24_17 : good 3 24 17 = true := by decide +kernel
theorem t3_24_18 : good 3 24 18 = true := by decide +kernel
theorem t3_24_20 : good 3 24 20 = true := by decide +kernel
theorem t3_24_24 : good 3 24 24 = true := by decide +kernel
theorem pair3_24 : masks.all (good 3 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t3_24_3,t3_24_5,t3_24_6,t3_24_9,t3_24_10,t3_24_12,t3_24_17,t3_24_18,t3_24_20,t3_24_24,Bool.true_and]
theorem arm3 : masks.all (fun y => masks.all (good 3 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 3 y)) = true
  simp only [List.all_cons,List.all_nil,pair3_3,pair3_5,pair3_6,pair3_9,pair3_10,pair3_12,pair3_17,pair3_18,pair3_20,pair3_24,Bool.true_and]
theorem t5_3_3 : good 5 3 3 = true := by decide +kernel
theorem t5_3_5 : good 5 3 5 = true := by decide +kernel
theorem t5_3_6 : good 5 3 6 = true := by decide +kernel
theorem t5_3_9 : good 5 3 9 = true := by decide +kernel
theorem t5_3_10 : good 5 3 10 = true := by decide +kernel
theorem t5_3_12 : good 5 3 12 = true := by decide +kernel
theorem t5_3_17 : good 5 3 17 = true := by decide +kernel
theorem t5_3_18 : good 5 3 18 = true := by decide +kernel
theorem t5_3_20 : good 5 3 20 = true := by decide +kernel
theorem t5_3_24 : good 5 3 24 = true := by decide +kernel
theorem pair5_3 : masks.all (good 5 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_3_3,t5_3_5,t5_3_6,t5_3_9,t5_3_10,t5_3_12,t5_3_17,t5_3_18,t5_3_20,t5_3_24,Bool.true_and]
theorem t5_5_3 : good 5 5 3 = true := by decide +kernel
theorem t5_5_5 : good 5 5 5 = true := by decide +kernel
theorem t5_5_6 : good 5 5 6 = true := by decide +kernel
theorem t5_5_9 : good 5 5 9 = true := by decide +kernel
theorem t5_5_10 : good 5 5 10 = true := by decide +kernel
theorem t5_5_12 : good 5 5 12 = true := by decide +kernel
theorem t5_5_17 : good 5 5 17 = true := by decide +kernel
theorem t5_5_18 : good 5 5 18 = true := by decide +kernel
theorem t5_5_20 : good 5 5 20 = true := by decide +kernel
theorem t5_5_24 : good 5 5 24 = true := by decide +kernel
theorem pair5_5 : masks.all (good 5 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_5_3,t5_5_5,t5_5_6,t5_5_9,t5_5_10,t5_5_12,t5_5_17,t5_5_18,t5_5_20,t5_5_24,Bool.true_and]
theorem t5_6_3 : good 5 6 3 = true := by decide +kernel
theorem t5_6_5 : good 5 6 5 = true := by decide +kernel
theorem t5_6_6 : good 5 6 6 = true := by decide +kernel
theorem t5_6_9 : good 5 6 9 = true := by decide +kernel
theorem t5_6_10 : good 5 6 10 = true := by decide +kernel
theorem t5_6_12 : good 5 6 12 = true := by decide +kernel
theorem t5_6_17 : good 5 6 17 = true := by decide +kernel
theorem t5_6_18 : good 5 6 18 = true := by decide +kernel
theorem t5_6_20 : good 5 6 20 = true := by decide +kernel
theorem t5_6_24 : good 5 6 24 = true := by decide +kernel
theorem pair5_6 : masks.all (good 5 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_6_3,t5_6_5,t5_6_6,t5_6_9,t5_6_10,t5_6_12,t5_6_17,t5_6_18,t5_6_20,t5_6_24,Bool.true_and]
theorem t5_9_3 : good 5 9 3 = true := by decide +kernel
theorem t5_9_5 : good 5 9 5 = true := by decide +kernel
theorem t5_9_6 : good 5 9 6 = true := by decide +kernel
theorem t5_9_9 : good 5 9 9 = true := by decide +kernel
theorem t5_9_10 : good 5 9 10 = true := by decide +kernel
theorem t5_9_12 : good 5 9 12 = true := by decide +kernel
theorem t5_9_17 : good 5 9 17 = true := by decide +kernel
theorem t5_9_18 : good 5 9 18 = true := by decide +kernel
theorem t5_9_20 : good 5 9 20 = true := by decide +kernel
theorem t5_9_24 : good 5 9 24 = true := by decide +kernel
theorem pair5_9 : masks.all (good 5 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_9_3,t5_9_5,t5_9_6,t5_9_9,t5_9_10,t5_9_12,t5_9_17,t5_9_18,t5_9_20,t5_9_24,Bool.true_and]
theorem t5_10_3 : good 5 10 3 = true := by decide +kernel
theorem t5_10_5 : good 5 10 5 = true := by decide +kernel
theorem t5_10_6 : good 5 10 6 = true := by decide +kernel
theorem t5_10_9 : good 5 10 9 = true := by decide +kernel
theorem t5_10_10 : good 5 10 10 = true := by decide +kernel
theorem t5_10_12 : good 5 10 12 = true := by decide +kernel
theorem t5_10_17 : good 5 10 17 = true := by decide +kernel
theorem t5_10_18 : good 5 10 18 = true := by decide +kernel
theorem t5_10_20 : good 5 10 20 = true := by decide +kernel
theorem t5_10_24 : good 5 10 24 = true := by decide +kernel
theorem pair5_10 : masks.all (good 5 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_10_3,t5_10_5,t5_10_6,t5_10_9,t5_10_10,t5_10_12,t5_10_17,t5_10_18,t5_10_20,t5_10_24,Bool.true_and]
theorem t5_12_3 : good 5 12 3 = true := by decide +kernel
theorem t5_12_5 : good 5 12 5 = true := by decide +kernel
theorem t5_12_6 : good 5 12 6 = true := by decide +kernel
theorem t5_12_9 : good 5 12 9 = true := by decide +kernel
theorem t5_12_10 : good 5 12 10 = true := by decide +kernel
theorem t5_12_12 : good 5 12 12 = true := by decide +kernel
theorem t5_12_17 : good 5 12 17 = true := by decide +kernel
theorem t5_12_18 : good 5 12 18 = true := by decide +kernel
theorem t5_12_20 : good 5 12 20 = true := by decide +kernel
theorem t5_12_24 : good 5 12 24 = true := by decide +kernel
theorem pair5_12 : masks.all (good 5 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_12_3,t5_12_5,t5_12_6,t5_12_9,t5_12_10,t5_12_12,t5_12_17,t5_12_18,t5_12_20,t5_12_24,Bool.true_and]
theorem t5_17_3 : good 5 17 3 = true := by decide +kernel
theorem t5_17_5 : good 5 17 5 = true := by decide +kernel
theorem t5_17_6 : good 5 17 6 = true := by decide +kernel
theorem t5_17_9 : good 5 17 9 = true := by decide +kernel
theorem t5_17_10 : good 5 17 10 = true := by decide +kernel
theorem t5_17_12 : good 5 17 12 = true := by decide +kernel
theorem t5_17_17 : good 5 17 17 = true := by decide +kernel
theorem t5_17_18 : good 5 17 18 = true := by decide +kernel
theorem t5_17_20 : good 5 17 20 = true := by decide +kernel
theorem t5_17_24 : good 5 17 24 = true := by decide +kernel
theorem pair5_17 : masks.all (good 5 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_17_3,t5_17_5,t5_17_6,t5_17_9,t5_17_10,t5_17_12,t5_17_17,t5_17_18,t5_17_20,t5_17_24,Bool.true_and]
theorem t5_18_3 : good 5 18 3 = true := by decide +kernel
theorem t5_18_5 : good 5 18 5 = true := by decide +kernel
theorem t5_18_6 : good 5 18 6 = true := by decide +kernel
theorem t5_18_9 : good 5 18 9 = true := by decide +kernel
theorem t5_18_10 : good 5 18 10 = true := by decide +kernel
theorem t5_18_12 : good 5 18 12 = true := by decide +kernel
theorem t5_18_17 : good 5 18 17 = true := by decide +kernel
theorem t5_18_18 : good 5 18 18 = true := by decide +kernel
theorem t5_18_20 : good 5 18 20 = true := by decide +kernel
theorem t5_18_24 : good 5 18 24 = true := by decide +kernel
theorem pair5_18 : masks.all (good 5 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_18_3,t5_18_5,t5_18_6,t5_18_9,t5_18_10,t5_18_12,t5_18_17,t5_18_18,t5_18_20,t5_18_24,Bool.true_and]
theorem t5_20_3 : good 5 20 3 = true := by decide +kernel
theorem t5_20_5 : good 5 20 5 = true := by decide +kernel
theorem t5_20_6 : good 5 20 6 = true := by decide +kernel
theorem t5_20_9 : good 5 20 9 = true := by decide +kernel
theorem t5_20_10 : good 5 20 10 = true := by decide +kernel
theorem t5_20_12 : good 5 20 12 = true := by decide +kernel
theorem t5_20_17 : good 5 20 17 = true := by decide +kernel
theorem t5_20_18 : good 5 20 18 = true := by decide +kernel
theorem t5_20_20 : good 5 20 20 = true := by decide +kernel
theorem t5_20_24 : good 5 20 24 = true := by decide +kernel
theorem pair5_20 : masks.all (good 5 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_20_3,t5_20_5,t5_20_6,t5_20_9,t5_20_10,t5_20_12,t5_20_17,t5_20_18,t5_20_20,t5_20_24,Bool.true_and]
theorem t5_24_3 : good 5 24 3 = true := by decide +kernel
theorem t5_24_5 : good 5 24 5 = true := by decide +kernel
theorem t5_24_6 : good 5 24 6 = true := by decide +kernel
theorem t5_24_9 : good 5 24 9 = true := by decide +kernel
theorem t5_24_10 : good 5 24 10 = true := by decide +kernel
theorem t5_24_12 : good 5 24 12 = true := by decide +kernel
theorem t5_24_17 : good 5 24 17 = true := by decide +kernel
theorem t5_24_18 : good 5 24 18 = true := by decide +kernel
theorem t5_24_20 : good 5 24 20 = true := by decide +kernel
theorem t5_24_24 : good 5 24 24 = true := by decide +kernel
theorem pair5_24 : masks.all (good 5 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t5_24_3,t5_24_5,t5_24_6,t5_24_9,t5_24_10,t5_24_12,t5_24_17,t5_24_18,t5_24_20,t5_24_24,Bool.true_and]
theorem arm5 : masks.all (fun y => masks.all (good 5 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 5 y)) = true
  simp only [List.all_cons,List.all_nil,pair5_3,pair5_5,pair5_6,pair5_9,pair5_10,pair5_12,pair5_17,pair5_18,pair5_20,pair5_24,Bool.true_and]
theorem t6_3_3 : good 6 3 3 = true := by decide +kernel
theorem t6_3_5 : good 6 3 5 = true := by decide +kernel
theorem t6_3_6 : good 6 3 6 = true := by decide +kernel
theorem t6_3_9 : good 6 3 9 = true := by decide +kernel
theorem t6_3_10 : good 6 3 10 = true := by decide +kernel
theorem t6_3_12 : good 6 3 12 = true := by decide +kernel
theorem t6_3_17 : good 6 3 17 = true := by decide +kernel
theorem t6_3_18 : good 6 3 18 = true := by decide +kernel
theorem t6_3_20 : good 6 3 20 = true := by decide +kernel
theorem t6_3_24 : good 6 3 24 = true := by decide +kernel
theorem pair6_3 : masks.all (good 6 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_3_3,t6_3_5,t6_3_6,t6_3_9,t6_3_10,t6_3_12,t6_3_17,t6_3_18,t6_3_20,t6_3_24,Bool.true_and]
theorem t6_5_3 : good 6 5 3 = true := by decide +kernel
theorem t6_5_5 : good 6 5 5 = true := by decide +kernel
theorem t6_5_6 : good 6 5 6 = true := by decide +kernel
theorem t6_5_9 : good 6 5 9 = true := by decide +kernel
theorem t6_5_10 : good 6 5 10 = true := by decide +kernel
theorem t6_5_12 : good 6 5 12 = true := by decide +kernel
theorem t6_5_17 : good 6 5 17 = true := by decide +kernel
theorem t6_5_18 : good 6 5 18 = true := by decide +kernel
theorem t6_5_20 : good 6 5 20 = true := by decide +kernel
theorem t6_5_24 : good 6 5 24 = true := by decide +kernel
theorem pair6_5 : masks.all (good 6 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_5_3,t6_5_5,t6_5_6,t6_5_9,t6_5_10,t6_5_12,t6_5_17,t6_5_18,t6_5_20,t6_5_24,Bool.true_and]
theorem t6_6_3 : good 6 6 3 = true := by decide +kernel
theorem t6_6_5 : good 6 6 5 = true := by decide +kernel
theorem t6_6_6 : good 6 6 6 = true := by decide +kernel
theorem t6_6_9 : good 6 6 9 = true := by decide +kernel
theorem t6_6_10 : good 6 6 10 = true := by decide +kernel
theorem t6_6_12 : good 6 6 12 = true := by decide +kernel
theorem t6_6_17 : good 6 6 17 = true := by decide +kernel
theorem t6_6_18 : good 6 6 18 = true := by decide +kernel
theorem t6_6_20 : good 6 6 20 = true := by decide +kernel
theorem t6_6_24 : good 6 6 24 = true := by decide +kernel
theorem pair6_6 : masks.all (good 6 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_6_3,t6_6_5,t6_6_6,t6_6_9,t6_6_10,t6_6_12,t6_6_17,t6_6_18,t6_6_20,t6_6_24,Bool.true_and]
theorem t6_9_3 : good 6 9 3 = true := by decide +kernel
theorem t6_9_5 : good 6 9 5 = true := by decide +kernel
theorem t6_9_6 : good 6 9 6 = true := by decide +kernel
theorem t6_9_9 : good 6 9 9 = true := by decide +kernel
theorem t6_9_10 : good 6 9 10 = true := by decide +kernel
theorem t6_9_12 : good 6 9 12 = true := by decide +kernel
theorem t6_9_17 : good 6 9 17 = true := by decide +kernel
theorem t6_9_18 : good 6 9 18 = true := by decide +kernel
theorem t6_9_20 : good 6 9 20 = true := by decide +kernel
theorem t6_9_24 : good 6 9 24 = true := by decide +kernel
theorem pair6_9 : masks.all (good 6 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_9_3,t6_9_5,t6_9_6,t6_9_9,t6_9_10,t6_9_12,t6_9_17,t6_9_18,t6_9_20,t6_9_24,Bool.true_and]
theorem t6_10_3 : good 6 10 3 = true := by decide +kernel
theorem t6_10_5 : good 6 10 5 = true := by decide +kernel
theorem t6_10_6 : good 6 10 6 = true := by decide +kernel
theorem t6_10_9 : good 6 10 9 = true := by decide +kernel
theorem t6_10_10 : good 6 10 10 = true := by decide +kernel
theorem t6_10_12 : good 6 10 12 = true := by decide +kernel
theorem t6_10_17 : good 6 10 17 = true := by decide +kernel
theorem t6_10_18 : good 6 10 18 = true := by decide +kernel
theorem t6_10_20 : good 6 10 20 = true := by decide +kernel
theorem t6_10_24 : good 6 10 24 = true := by decide +kernel
theorem pair6_10 : masks.all (good 6 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_10_3,t6_10_5,t6_10_6,t6_10_9,t6_10_10,t6_10_12,t6_10_17,t6_10_18,t6_10_20,t6_10_24,Bool.true_and]
theorem t6_12_3 : good 6 12 3 = true := by decide +kernel
theorem t6_12_5 : good 6 12 5 = true := by decide +kernel
theorem t6_12_6 : good 6 12 6 = true := by decide +kernel
theorem t6_12_9 : good 6 12 9 = true := by decide +kernel
theorem t6_12_10 : good 6 12 10 = true := by decide +kernel
theorem t6_12_12 : good 6 12 12 = true := by decide +kernel
theorem t6_12_17 : good 6 12 17 = true := by decide +kernel
theorem t6_12_18 : good 6 12 18 = true := by decide +kernel
theorem t6_12_20 : good 6 12 20 = true := by decide +kernel
theorem t6_12_24 : good 6 12 24 = true := by decide +kernel
theorem pair6_12 : masks.all (good 6 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_12_3,t6_12_5,t6_12_6,t6_12_9,t6_12_10,t6_12_12,t6_12_17,t6_12_18,t6_12_20,t6_12_24,Bool.true_and]
theorem t6_17_3 : good 6 17 3 = true := by decide +kernel
theorem t6_17_5 : good 6 17 5 = true := by decide +kernel
theorem t6_17_6 : good 6 17 6 = true := by decide +kernel
theorem t6_17_9 : good 6 17 9 = true := by decide +kernel
theorem t6_17_10 : good 6 17 10 = true := by decide +kernel
theorem t6_17_12 : good 6 17 12 = true := by decide +kernel
theorem t6_17_17 : good 6 17 17 = true := by decide +kernel
theorem t6_17_18 : good 6 17 18 = true := by decide +kernel
theorem t6_17_20 : good 6 17 20 = true := by decide +kernel
theorem t6_17_24 : good 6 17 24 = true := by decide +kernel
theorem pair6_17 : masks.all (good 6 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_17_3,t6_17_5,t6_17_6,t6_17_9,t6_17_10,t6_17_12,t6_17_17,t6_17_18,t6_17_20,t6_17_24,Bool.true_and]
theorem t6_18_3 : good 6 18 3 = true := by decide +kernel
theorem t6_18_5 : good 6 18 5 = true := by decide +kernel
theorem t6_18_6 : good 6 18 6 = true := by decide +kernel
theorem t6_18_9 : good 6 18 9 = true := by decide +kernel
theorem t6_18_10 : good 6 18 10 = true := by decide +kernel
theorem t6_18_12 : good 6 18 12 = true := by decide +kernel
theorem t6_18_17 : good 6 18 17 = true := by decide +kernel
theorem t6_18_18 : good 6 18 18 = true := by decide +kernel
theorem t6_18_20 : good 6 18 20 = true := by decide +kernel
theorem t6_18_24 : good 6 18 24 = true := by decide +kernel
theorem pair6_18 : masks.all (good 6 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_18_3,t6_18_5,t6_18_6,t6_18_9,t6_18_10,t6_18_12,t6_18_17,t6_18_18,t6_18_20,t6_18_24,Bool.true_and]
theorem t6_20_3 : good 6 20 3 = true := by decide +kernel
theorem t6_20_5 : good 6 20 5 = true := by decide +kernel
theorem t6_20_6 : good 6 20 6 = true := by decide +kernel
theorem t6_20_9 : good 6 20 9 = true := by decide +kernel
theorem t6_20_10 : good 6 20 10 = true := by decide +kernel
theorem t6_20_12 : good 6 20 12 = true := by decide +kernel
theorem t6_20_17 : good 6 20 17 = true := by decide +kernel
theorem t6_20_18 : good 6 20 18 = true := by decide +kernel
theorem t6_20_20 : good 6 20 20 = true := by decide +kernel
theorem t6_20_24 : good 6 20 24 = true := by decide +kernel
theorem pair6_20 : masks.all (good 6 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_20_3,t6_20_5,t6_20_6,t6_20_9,t6_20_10,t6_20_12,t6_20_17,t6_20_18,t6_20_20,t6_20_24,Bool.true_and]
theorem t6_24_3 : good 6 24 3 = true := by decide +kernel
theorem t6_24_5 : good 6 24 5 = true := by decide +kernel
theorem t6_24_6 : good 6 24 6 = true := by decide +kernel
theorem t6_24_9 : good 6 24 9 = true := by decide +kernel
theorem t6_24_10 : good 6 24 10 = true := by decide +kernel
theorem t6_24_12 : good 6 24 12 = true := by decide +kernel
theorem t6_24_17 : good 6 24 17 = true := by decide +kernel
theorem t6_24_18 : good 6 24 18 = true := by decide +kernel
theorem t6_24_20 : good 6 24 20 = true := by decide +kernel
theorem t6_24_24 : good 6 24 24 = true := by decide +kernel
theorem pair6_24 : masks.all (good 6 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t6_24_3,t6_24_5,t6_24_6,t6_24_9,t6_24_10,t6_24_12,t6_24_17,t6_24_18,t6_24_20,t6_24_24,Bool.true_and]
theorem arm6 : masks.all (fun y => masks.all (good 6 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 6 y)) = true
  simp only [List.all_cons,List.all_nil,pair6_3,pair6_5,pair6_6,pair6_9,pair6_10,pair6_12,pair6_17,pair6_18,pair6_20,pair6_24,Bool.true_and]
theorem t9_3_3 : good 9 3 3 = true := by decide +kernel
theorem t9_3_5 : good 9 3 5 = true := by decide +kernel
theorem t9_3_6 : good 9 3 6 = true := by decide +kernel
theorem t9_3_9 : good 9 3 9 = true := by decide +kernel
theorem t9_3_10 : good 9 3 10 = true := by decide +kernel
theorem t9_3_12 : good 9 3 12 = true := by decide +kernel
theorem t9_3_17 : good 9 3 17 = true := by decide +kernel
theorem t9_3_18 : good 9 3 18 = true := by decide +kernel
theorem t9_3_20 : good 9 3 20 = true := by decide +kernel
theorem t9_3_24 : good 9 3 24 = true := by decide +kernel
theorem pair9_3 : masks.all (good 9 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_3_3,t9_3_5,t9_3_6,t9_3_9,t9_3_10,t9_3_12,t9_3_17,t9_3_18,t9_3_20,t9_3_24,Bool.true_and]
theorem t9_5_3 : good 9 5 3 = true := by decide +kernel
theorem t9_5_5 : good 9 5 5 = true := by decide +kernel
theorem t9_5_6 : good 9 5 6 = true := by decide +kernel
theorem t9_5_9 : good 9 5 9 = true := by decide +kernel
theorem t9_5_10 : good 9 5 10 = true := by decide +kernel
theorem t9_5_12 : good 9 5 12 = true := by decide +kernel
theorem t9_5_17 : good 9 5 17 = true := by decide +kernel
theorem t9_5_18 : good 9 5 18 = true := by decide +kernel
theorem t9_5_20 : good 9 5 20 = true := by decide +kernel
theorem t9_5_24 : good 9 5 24 = true := by decide +kernel
theorem pair9_5 : masks.all (good 9 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_5_3,t9_5_5,t9_5_6,t9_5_9,t9_5_10,t9_5_12,t9_5_17,t9_5_18,t9_5_20,t9_5_24,Bool.true_and]
theorem t9_6_3 : good 9 6 3 = true := by decide +kernel
theorem t9_6_5 : good 9 6 5 = true := by decide +kernel
theorem t9_6_6 : good 9 6 6 = true := by decide +kernel
theorem t9_6_9 : good 9 6 9 = true := by decide +kernel
theorem t9_6_10 : good 9 6 10 = true := by decide +kernel
theorem t9_6_12 : good 9 6 12 = true := by decide +kernel
theorem t9_6_17 : good 9 6 17 = true := by decide +kernel
theorem t9_6_18 : good 9 6 18 = true := by decide +kernel
theorem t9_6_20 : good 9 6 20 = true := by decide +kernel
theorem t9_6_24 : good 9 6 24 = true := by decide +kernel
theorem pair9_6 : masks.all (good 9 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_6_3,t9_6_5,t9_6_6,t9_6_9,t9_6_10,t9_6_12,t9_6_17,t9_6_18,t9_6_20,t9_6_24,Bool.true_and]
theorem t9_9_3 : good 9 9 3 = true := by decide +kernel
theorem t9_9_5 : good 9 9 5 = true := by decide +kernel
theorem t9_9_6 : good 9 9 6 = true := by decide +kernel
theorem t9_9_9 : good 9 9 9 = true := by decide +kernel
theorem t9_9_10 : good 9 9 10 = true := by decide +kernel
theorem t9_9_12 : good 9 9 12 = true := by decide +kernel
theorem t9_9_17 : good 9 9 17 = true := by decide +kernel
theorem t9_9_18 : good 9 9 18 = true := by decide +kernel
theorem t9_9_20 : good 9 9 20 = true := by decide +kernel
theorem t9_9_24 : good 9 9 24 = true := by decide +kernel
theorem pair9_9 : masks.all (good 9 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_9_3,t9_9_5,t9_9_6,t9_9_9,t9_9_10,t9_9_12,t9_9_17,t9_9_18,t9_9_20,t9_9_24,Bool.true_and]
theorem t9_10_3 : good 9 10 3 = true := by decide +kernel
theorem t9_10_5 : good 9 10 5 = true := by decide +kernel
theorem t9_10_6 : good 9 10 6 = true := by decide +kernel
theorem t9_10_9 : good 9 10 9 = true := by decide +kernel
theorem t9_10_10 : good 9 10 10 = true := by decide +kernel
theorem t9_10_12 : good 9 10 12 = true := by decide +kernel
theorem t9_10_17 : good 9 10 17 = true := by decide +kernel
theorem t9_10_18 : good 9 10 18 = true := by decide +kernel
theorem t9_10_20 : good 9 10 20 = true := by decide +kernel
theorem t9_10_24 : good 9 10 24 = true := by decide +kernel
theorem pair9_10 : masks.all (good 9 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_10_3,t9_10_5,t9_10_6,t9_10_9,t9_10_10,t9_10_12,t9_10_17,t9_10_18,t9_10_20,t9_10_24,Bool.true_and]
theorem t9_12_3 : good 9 12 3 = true := by decide +kernel
theorem t9_12_5 : good 9 12 5 = true := by decide +kernel
theorem t9_12_6 : good 9 12 6 = true := by decide +kernel
theorem t9_12_9 : good 9 12 9 = true := by decide +kernel
theorem t9_12_10 : good 9 12 10 = true := by decide +kernel
theorem t9_12_12 : good 9 12 12 = true := by decide +kernel
theorem t9_12_17 : good 9 12 17 = true := by decide +kernel
theorem t9_12_18 : good 9 12 18 = true := by decide +kernel
theorem t9_12_20 : good 9 12 20 = true := by decide +kernel
theorem t9_12_24 : good 9 12 24 = true := by decide +kernel
theorem pair9_12 : masks.all (good 9 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_12_3,t9_12_5,t9_12_6,t9_12_9,t9_12_10,t9_12_12,t9_12_17,t9_12_18,t9_12_20,t9_12_24,Bool.true_and]
theorem t9_17_3 : good 9 17 3 = true := by decide +kernel
theorem t9_17_5 : good 9 17 5 = true := by decide +kernel
theorem t9_17_6 : good 9 17 6 = true := by decide +kernel
theorem t9_17_9 : good 9 17 9 = true := by decide +kernel
theorem t9_17_10 : good 9 17 10 = true := by decide +kernel
theorem t9_17_12 : good 9 17 12 = true := by decide +kernel
theorem t9_17_17 : good 9 17 17 = true := by decide +kernel
theorem t9_17_18 : good 9 17 18 = true := by decide +kernel
theorem t9_17_20 : good 9 17 20 = true := by decide +kernel
theorem t9_17_24 : good 9 17 24 = true := by decide +kernel
theorem pair9_17 : masks.all (good 9 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_17_3,t9_17_5,t9_17_6,t9_17_9,t9_17_10,t9_17_12,t9_17_17,t9_17_18,t9_17_20,t9_17_24,Bool.true_and]
theorem t9_18_3 : good 9 18 3 = true := by decide +kernel
theorem t9_18_5 : good 9 18 5 = true := by decide +kernel
theorem t9_18_6 : good 9 18 6 = true := by decide +kernel
theorem t9_18_9 : good 9 18 9 = true := by decide +kernel
theorem t9_18_10 : good 9 18 10 = true := by decide +kernel
theorem t9_18_12 : good 9 18 12 = true := by decide +kernel
theorem t9_18_17 : good 9 18 17 = true := by decide +kernel
theorem t9_18_18 : good 9 18 18 = true := by decide +kernel
theorem t9_18_20 : good 9 18 20 = true := by decide +kernel
theorem t9_18_24 : good 9 18 24 = true := by decide +kernel
theorem pair9_18 : masks.all (good 9 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_18_3,t9_18_5,t9_18_6,t9_18_9,t9_18_10,t9_18_12,t9_18_17,t9_18_18,t9_18_20,t9_18_24,Bool.true_and]
theorem t9_20_3 : good 9 20 3 = true := by decide +kernel
theorem t9_20_5 : good 9 20 5 = true := by decide +kernel
theorem t9_20_6 : good 9 20 6 = true := by decide +kernel
theorem t9_20_9 : good 9 20 9 = true := by decide +kernel
theorem t9_20_10 : good 9 20 10 = true := by decide +kernel
theorem t9_20_12 : good 9 20 12 = true := by decide +kernel
theorem t9_20_17 : good 9 20 17 = true := by decide +kernel
theorem t9_20_18 : good 9 20 18 = true := by decide +kernel
theorem t9_20_20 : good 9 20 20 = true := by decide +kernel
theorem t9_20_24 : good 9 20 24 = true := by decide +kernel
theorem pair9_20 : masks.all (good 9 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_20_3,t9_20_5,t9_20_6,t9_20_9,t9_20_10,t9_20_12,t9_20_17,t9_20_18,t9_20_20,t9_20_24,Bool.true_and]
theorem t9_24_3 : good 9 24 3 = true := by decide +kernel
theorem t9_24_5 : good 9 24 5 = true := by decide +kernel
theorem t9_24_6 : good 9 24 6 = true := by decide +kernel
theorem t9_24_9 : good 9 24 9 = true := by decide +kernel
theorem t9_24_10 : good 9 24 10 = true := by decide +kernel
theorem t9_24_12 : good 9 24 12 = true := by decide +kernel
theorem t9_24_17 : good 9 24 17 = true := by decide +kernel
theorem t9_24_18 : good 9 24 18 = true := by decide +kernel
theorem t9_24_20 : good 9 24 20 = true := by decide +kernel
theorem t9_24_24 : good 9 24 24 = true := by decide +kernel
theorem pair9_24 : masks.all (good 9 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t9_24_3,t9_24_5,t9_24_6,t9_24_9,t9_24_10,t9_24_12,t9_24_17,t9_24_18,t9_24_20,t9_24_24,Bool.true_and]
theorem arm9 : masks.all (fun y => masks.all (good 9 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 9 y)) = true
  simp only [List.all_cons,List.all_nil,pair9_3,pair9_5,pair9_6,pair9_9,pair9_10,pair9_12,pair9_17,pair9_18,pair9_20,pair9_24,Bool.true_and]
theorem t10_3_3 : good 10 3 3 = true := by decide +kernel
theorem t10_3_5 : good 10 3 5 = true := by decide +kernel
theorem t10_3_6 : good 10 3 6 = true := by decide +kernel
theorem t10_3_9 : good 10 3 9 = true := by decide +kernel
theorem t10_3_10 : good 10 3 10 = true := by decide +kernel
theorem t10_3_12 : good 10 3 12 = true := by decide +kernel
theorem t10_3_17 : good 10 3 17 = true := by decide +kernel
theorem t10_3_18 : good 10 3 18 = true := by decide +kernel
theorem t10_3_20 : good 10 3 20 = true := by decide +kernel
theorem t10_3_24 : good 10 3 24 = true := by decide +kernel
theorem pair10_3 : masks.all (good 10 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_3_3,t10_3_5,t10_3_6,t10_3_9,t10_3_10,t10_3_12,t10_3_17,t10_3_18,t10_3_20,t10_3_24,Bool.true_and]
theorem t10_5_3 : good 10 5 3 = true := by decide +kernel
theorem t10_5_5 : good 10 5 5 = true := by decide +kernel
theorem t10_5_6 : good 10 5 6 = true := by decide +kernel
theorem t10_5_9 : good 10 5 9 = true := by decide +kernel
theorem t10_5_10 : good 10 5 10 = true := by decide +kernel
theorem t10_5_12 : good 10 5 12 = true := by decide +kernel
theorem t10_5_17 : good 10 5 17 = true := by decide +kernel
theorem t10_5_18 : good 10 5 18 = true := by decide +kernel
theorem t10_5_20 : good 10 5 20 = true := by decide +kernel
theorem t10_5_24 : good 10 5 24 = true := by decide +kernel
theorem pair10_5 : masks.all (good 10 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_5_3,t10_5_5,t10_5_6,t10_5_9,t10_5_10,t10_5_12,t10_5_17,t10_5_18,t10_5_20,t10_5_24,Bool.true_and]
theorem t10_6_3 : good 10 6 3 = true := by decide +kernel
theorem t10_6_5 : good 10 6 5 = true := by decide +kernel
theorem t10_6_6 : good 10 6 6 = true := by decide +kernel
theorem t10_6_9 : good 10 6 9 = true := by decide +kernel
theorem t10_6_10 : good 10 6 10 = true := by decide +kernel
theorem t10_6_12 : good 10 6 12 = true := by decide +kernel
theorem t10_6_17 : good 10 6 17 = true := by decide +kernel
theorem t10_6_18 : good 10 6 18 = true := by decide +kernel
theorem t10_6_20 : good 10 6 20 = true := by decide +kernel
theorem t10_6_24 : good 10 6 24 = true := by decide +kernel
theorem pair10_6 : masks.all (good 10 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_6_3,t10_6_5,t10_6_6,t10_6_9,t10_6_10,t10_6_12,t10_6_17,t10_6_18,t10_6_20,t10_6_24,Bool.true_and]
theorem t10_9_3 : good 10 9 3 = true := by decide +kernel
theorem t10_9_5 : good 10 9 5 = true := by decide +kernel
theorem t10_9_6 : good 10 9 6 = true := by decide +kernel
theorem t10_9_9 : good 10 9 9 = true := by decide +kernel
theorem t10_9_10 : good 10 9 10 = true := by decide +kernel
theorem t10_9_12 : good 10 9 12 = true := by decide +kernel
theorem t10_9_17 : good 10 9 17 = true := by decide +kernel
theorem t10_9_18 : good 10 9 18 = true := by decide +kernel
theorem t10_9_20 : good 10 9 20 = true := by decide +kernel
theorem t10_9_24 : good 10 9 24 = true := by decide +kernel
theorem pair10_9 : masks.all (good 10 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_9_3,t10_9_5,t10_9_6,t10_9_9,t10_9_10,t10_9_12,t10_9_17,t10_9_18,t10_9_20,t10_9_24,Bool.true_and]
theorem t10_10_3 : good 10 10 3 = true := by decide +kernel
theorem t10_10_5 : good 10 10 5 = true := by decide +kernel
theorem t10_10_6 : good 10 10 6 = true := by decide +kernel
theorem t10_10_9 : good 10 10 9 = true := by decide +kernel
theorem t10_10_10 : good 10 10 10 = true := by decide +kernel
theorem t10_10_12 : good 10 10 12 = true := by decide +kernel
theorem t10_10_17 : good 10 10 17 = true := by decide +kernel
theorem t10_10_18 : good 10 10 18 = true := by decide +kernel
theorem t10_10_20 : good 10 10 20 = true := by decide +kernel
theorem t10_10_24 : good 10 10 24 = true := by decide +kernel
theorem pair10_10 : masks.all (good 10 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_10_3,t10_10_5,t10_10_6,t10_10_9,t10_10_10,t10_10_12,t10_10_17,t10_10_18,t10_10_20,t10_10_24,Bool.true_and]
theorem t10_12_3 : good 10 12 3 = true := by decide +kernel
theorem t10_12_5 : good 10 12 5 = true := by decide +kernel
theorem t10_12_6 : good 10 12 6 = true := by decide +kernel
theorem t10_12_9 : good 10 12 9 = true := by decide +kernel
theorem t10_12_10 : good 10 12 10 = true := by decide +kernel
theorem t10_12_12 : good 10 12 12 = true := by decide +kernel
theorem t10_12_17 : good 10 12 17 = true := by decide +kernel
theorem t10_12_18 : good 10 12 18 = true := by decide +kernel
theorem t10_12_20 : good 10 12 20 = true := by decide +kernel
theorem t10_12_24 : good 10 12 24 = true := by decide +kernel
theorem pair10_12 : masks.all (good 10 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_12_3,t10_12_5,t10_12_6,t10_12_9,t10_12_10,t10_12_12,t10_12_17,t10_12_18,t10_12_20,t10_12_24,Bool.true_and]
theorem t10_17_3 : good 10 17 3 = true := by decide +kernel
theorem t10_17_5 : good 10 17 5 = true := by decide +kernel
theorem t10_17_6 : good 10 17 6 = true := by decide +kernel
theorem t10_17_9 : good 10 17 9 = true := by decide +kernel
theorem t10_17_10 : good 10 17 10 = true := by decide +kernel
theorem t10_17_12 : good 10 17 12 = true := by decide +kernel
theorem t10_17_17 : good 10 17 17 = true := by decide +kernel
theorem t10_17_18 : good 10 17 18 = true := by decide +kernel
theorem t10_17_20 : good 10 17 20 = true := by decide +kernel
theorem t10_17_24 : good 10 17 24 = true := by decide +kernel
theorem pair10_17 : masks.all (good 10 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_17_3,t10_17_5,t10_17_6,t10_17_9,t10_17_10,t10_17_12,t10_17_17,t10_17_18,t10_17_20,t10_17_24,Bool.true_and]
theorem t10_18_3 : good 10 18 3 = true := by decide +kernel
theorem t10_18_5 : good 10 18 5 = true := by decide +kernel
theorem t10_18_6 : good 10 18 6 = true := by decide +kernel
theorem t10_18_9 : good 10 18 9 = true := by decide +kernel
theorem t10_18_10 : good 10 18 10 = true := by decide +kernel
theorem t10_18_12 : good 10 18 12 = true := by decide +kernel
theorem t10_18_17 : good 10 18 17 = true := by decide +kernel
theorem t10_18_18 : good 10 18 18 = true := by decide +kernel
theorem t10_18_20 : good 10 18 20 = true := by decide +kernel
theorem t10_18_24 : good 10 18 24 = true := by decide +kernel
theorem pair10_18 : masks.all (good 10 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_18_3,t10_18_5,t10_18_6,t10_18_9,t10_18_10,t10_18_12,t10_18_17,t10_18_18,t10_18_20,t10_18_24,Bool.true_and]
theorem t10_20_3 : good 10 20 3 = true := by decide +kernel
theorem t10_20_5 : good 10 20 5 = true := by decide +kernel
theorem t10_20_6 : good 10 20 6 = true := by decide +kernel
theorem t10_20_9 : good 10 20 9 = true := by decide +kernel
theorem t10_20_10 : good 10 20 10 = true := by decide +kernel
theorem t10_20_12 : good 10 20 12 = true := by decide +kernel
theorem t10_20_17 : good 10 20 17 = true := by decide +kernel
theorem t10_20_18 : good 10 20 18 = true := by decide +kernel
theorem t10_20_20 : good 10 20 20 = true := by decide +kernel
theorem t10_20_24 : good 10 20 24 = true := by decide +kernel
theorem pair10_20 : masks.all (good 10 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_20_3,t10_20_5,t10_20_6,t10_20_9,t10_20_10,t10_20_12,t10_20_17,t10_20_18,t10_20_20,t10_20_24,Bool.true_and]
theorem t10_24_3 : good 10 24 3 = true := by decide +kernel
theorem t10_24_5 : good 10 24 5 = true := by decide +kernel
theorem t10_24_6 : good 10 24 6 = true := by decide +kernel
theorem t10_24_9 : good 10 24 9 = true := by decide +kernel
theorem t10_24_10 : good 10 24 10 = true := by decide +kernel
theorem t10_24_12 : good 10 24 12 = true := by decide +kernel
theorem t10_24_17 : good 10 24 17 = true := by decide +kernel
theorem t10_24_18 : good 10 24 18 = true := by decide +kernel
theorem t10_24_20 : good 10 24 20 = true := by decide +kernel
theorem t10_24_24 : good 10 24 24 = true := by decide +kernel
theorem pair10_24 : masks.all (good 10 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t10_24_3,t10_24_5,t10_24_6,t10_24_9,t10_24_10,t10_24_12,t10_24_17,t10_24_18,t10_24_20,t10_24_24,Bool.true_and]
theorem arm10 : masks.all (fun y => masks.all (good 10 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 10 y)) = true
  simp only [List.all_cons,List.all_nil,pair10_3,pair10_5,pair10_6,pair10_9,pair10_10,pair10_12,pair10_17,pair10_18,pair10_20,pair10_24,Bool.true_and]
theorem t12_3_3 : good 12 3 3 = true := by decide +kernel
theorem t12_3_5 : good 12 3 5 = true := by decide +kernel
theorem t12_3_6 : good 12 3 6 = true := by decide +kernel
theorem t12_3_9 : good 12 3 9 = true := by decide +kernel
theorem t12_3_10 : good 12 3 10 = true := by decide +kernel
theorem t12_3_12 : good 12 3 12 = true := by decide +kernel
theorem t12_3_17 : good 12 3 17 = true := by decide +kernel
theorem t12_3_18 : good 12 3 18 = true := by decide +kernel
theorem t12_3_20 : good 12 3 20 = true := by decide +kernel
theorem t12_3_24 : good 12 3 24 = true := by decide +kernel
theorem pair12_3 : masks.all (good 12 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_3_3,t12_3_5,t12_3_6,t12_3_9,t12_3_10,t12_3_12,t12_3_17,t12_3_18,t12_3_20,t12_3_24,Bool.true_and]
theorem t12_5_3 : good 12 5 3 = true := by decide +kernel
theorem t12_5_5 : good 12 5 5 = true := by decide +kernel
theorem t12_5_6 : good 12 5 6 = true := by decide +kernel
theorem t12_5_9 : good 12 5 9 = true := by decide +kernel
theorem t12_5_10 : good 12 5 10 = true := by decide +kernel
theorem t12_5_12 : good 12 5 12 = true := by decide +kernel
theorem t12_5_17 : good 12 5 17 = true := by decide +kernel
theorem t12_5_18 : good 12 5 18 = true := by decide +kernel
theorem t12_5_20 : good 12 5 20 = true := by decide +kernel
theorem t12_5_24 : good 12 5 24 = true := by decide +kernel
theorem pair12_5 : masks.all (good 12 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_5_3,t12_5_5,t12_5_6,t12_5_9,t12_5_10,t12_5_12,t12_5_17,t12_5_18,t12_5_20,t12_5_24,Bool.true_and]
theorem t12_6_3 : good 12 6 3 = true := by decide +kernel
theorem t12_6_5 : good 12 6 5 = true := by decide +kernel
theorem t12_6_6 : good 12 6 6 = true := by decide +kernel
theorem t12_6_9 : good 12 6 9 = true := by decide +kernel
theorem t12_6_10 : good 12 6 10 = true := by decide +kernel
theorem t12_6_12 : good 12 6 12 = true := by decide +kernel
theorem t12_6_17 : good 12 6 17 = true := by decide +kernel
theorem t12_6_18 : good 12 6 18 = true := by decide +kernel
theorem t12_6_20 : good 12 6 20 = true := by decide +kernel
theorem t12_6_24 : good 12 6 24 = true := by decide +kernel
theorem pair12_6 : masks.all (good 12 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_6_3,t12_6_5,t12_6_6,t12_6_9,t12_6_10,t12_6_12,t12_6_17,t12_6_18,t12_6_20,t12_6_24,Bool.true_and]
theorem t12_9_3 : good 12 9 3 = true := by decide +kernel
theorem t12_9_5 : good 12 9 5 = true := by decide +kernel
theorem t12_9_6 : good 12 9 6 = true := by decide +kernel
theorem t12_9_9 : good 12 9 9 = true := by decide +kernel
theorem t12_9_10 : good 12 9 10 = true := by decide +kernel
theorem t12_9_12 : good 12 9 12 = true := by decide +kernel
theorem t12_9_17 : good 12 9 17 = true := by decide +kernel
theorem t12_9_18 : good 12 9 18 = true := by decide +kernel
theorem t12_9_20 : good 12 9 20 = true := by decide +kernel
theorem t12_9_24 : good 12 9 24 = true := by decide +kernel
theorem pair12_9 : masks.all (good 12 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_9_3,t12_9_5,t12_9_6,t12_9_9,t12_9_10,t12_9_12,t12_9_17,t12_9_18,t12_9_20,t12_9_24,Bool.true_and]
theorem t12_10_3 : good 12 10 3 = true := by decide +kernel
theorem t12_10_5 : good 12 10 5 = true := by decide +kernel
theorem t12_10_6 : good 12 10 6 = true := by decide +kernel
theorem t12_10_9 : good 12 10 9 = true := by decide +kernel
theorem t12_10_10 : good 12 10 10 = true := by decide +kernel
theorem t12_10_12 : good 12 10 12 = true := by decide +kernel
theorem t12_10_17 : good 12 10 17 = true := by decide +kernel
theorem t12_10_18 : good 12 10 18 = true := by decide +kernel
theorem t12_10_20 : good 12 10 20 = true := by decide +kernel
theorem t12_10_24 : good 12 10 24 = true := by decide +kernel
theorem pair12_10 : masks.all (good 12 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_10_3,t12_10_5,t12_10_6,t12_10_9,t12_10_10,t12_10_12,t12_10_17,t12_10_18,t12_10_20,t12_10_24,Bool.true_and]
theorem t12_12_3 : good 12 12 3 = true := by decide +kernel
theorem t12_12_5 : good 12 12 5 = true := by decide +kernel
theorem t12_12_6 : good 12 12 6 = true := by decide +kernel
theorem t12_12_9 : good 12 12 9 = true := by decide +kernel
theorem t12_12_10 : good 12 12 10 = true := by decide +kernel
theorem t12_12_12 : good 12 12 12 = true := by decide +kernel
theorem t12_12_17 : good 12 12 17 = true := by decide +kernel
theorem t12_12_18 : good 12 12 18 = true := by decide +kernel
theorem t12_12_20 : good 12 12 20 = true := by decide +kernel
theorem t12_12_24 : good 12 12 24 = true := by decide +kernel
theorem pair12_12 : masks.all (good 12 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_12_3,t12_12_5,t12_12_6,t12_12_9,t12_12_10,t12_12_12,t12_12_17,t12_12_18,t12_12_20,t12_12_24,Bool.true_and]
theorem t12_17_3 : good 12 17 3 = true := by decide +kernel
theorem t12_17_5 : good 12 17 5 = true := by decide +kernel
theorem t12_17_6 : good 12 17 6 = true := by decide +kernel
theorem t12_17_9 : good 12 17 9 = true := by decide +kernel
theorem t12_17_10 : good 12 17 10 = true := by decide +kernel
theorem t12_17_12 : good 12 17 12 = true := by decide +kernel
theorem t12_17_17 : good 12 17 17 = true := by decide +kernel
theorem t12_17_18 : good 12 17 18 = true := by decide +kernel
theorem t12_17_20 : good 12 17 20 = true := by decide +kernel
theorem t12_17_24 : good 12 17 24 = true := by decide +kernel
theorem pair12_17 : masks.all (good 12 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_17_3,t12_17_5,t12_17_6,t12_17_9,t12_17_10,t12_17_12,t12_17_17,t12_17_18,t12_17_20,t12_17_24,Bool.true_and]
theorem t12_18_3 : good 12 18 3 = true := by decide +kernel
theorem t12_18_5 : good 12 18 5 = true := by decide +kernel
theorem t12_18_6 : good 12 18 6 = true := by decide +kernel
theorem t12_18_9 : good 12 18 9 = true := by decide +kernel
theorem t12_18_10 : good 12 18 10 = true := by decide +kernel
theorem t12_18_12 : good 12 18 12 = true := by decide +kernel
theorem t12_18_17 : good 12 18 17 = true := by decide +kernel
theorem t12_18_18 : good 12 18 18 = true := by decide +kernel
theorem t12_18_20 : good 12 18 20 = true := by decide +kernel
theorem t12_18_24 : good 12 18 24 = true := by decide +kernel
theorem pair12_18 : masks.all (good 12 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_18_3,t12_18_5,t12_18_6,t12_18_9,t12_18_10,t12_18_12,t12_18_17,t12_18_18,t12_18_20,t12_18_24,Bool.true_and]
theorem t12_20_3 : good 12 20 3 = true := by decide +kernel
theorem t12_20_5 : good 12 20 5 = true := by decide +kernel
theorem t12_20_6 : good 12 20 6 = true := by decide +kernel
theorem t12_20_9 : good 12 20 9 = true := by decide +kernel
theorem t12_20_10 : good 12 20 10 = true := by decide +kernel
theorem t12_20_12 : good 12 20 12 = true := by decide +kernel
theorem t12_20_17 : good 12 20 17 = true := by decide +kernel
theorem t12_20_18 : good 12 20 18 = true := by decide +kernel
theorem t12_20_20 : good 12 20 20 = true := by decide +kernel
theorem t12_20_24 : good 12 20 24 = true := by decide +kernel
theorem pair12_20 : masks.all (good 12 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_20_3,t12_20_5,t12_20_6,t12_20_9,t12_20_10,t12_20_12,t12_20_17,t12_20_18,t12_20_20,t12_20_24,Bool.true_and]
theorem t12_24_3 : good 12 24 3 = true := by decide +kernel
theorem t12_24_5 : good 12 24 5 = true := by decide +kernel
theorem t12_24_6 : good 12 24 6 = true := by decide +kernel
theorem t12_24_9 : good 12 24 9 = true := by decide +kernel
theorem t12_24_10 : good 12 24 10 = true := by decide +kernel
theorem t12_24_12 : good 12 24 12 = true := by decide +kernel
theorem t12_24_17 : good 12 24 17 = true := by decide +kernel
theorem t12_24_18 : good 12 24 18 = true := by decide +kernel
theorem t12_24_20 : good 12 24 20 = true := by decide +kernel
theorem t12_24_24 : good 12 24 24 = true := by decide +kernel
theorem pair12_24 : masks.all (good 12 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t12_24_3,t12_24_5,t12_24_6,t12_24_9,t12_24_10,t12_24_12,t12_24_17,t12_24_18,t12_24_20,t12_24_24,Bool.true_and]
theorem arm12 : masks.all (fun y => masks.all (good 12 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 12 y)) = true
  simp only [List.all_cons,List.all_nil,pair12_3,pair12_5,pair12_6,pair12_9,pair12_10,pair12_12,pair12_17,pair12_18,pair12_20,pair12_24,Bool.true_and]
theorem t17_3_3 : good 17 3 3 = true := by decide +kernel
theorem t17_3_5 : good 17 3 5 = true := by decide +kernel
theorem t17_3_6 : good 17 3 6 = true := by decide +kernel
theorem t17_3_9 : good 17 3 9 = true := by decide +kernel
theorem t17_3_10 : good 17 3 10 = true := by decide +kernel
theorem t17_3_12 : good 17 3 12 = true := by decide +kernel
theorem t17_3_17 : good 17 3 17 = true := by decide +kernel
theorem t17_3_18 : good 17 3 18 = true := by decide +kernel
theorem t17_3_20 : good 17 3 20 = true := by decide +kernel
theorem t17_3_24 : good 17 3 24 = true := by decide +kernel
theorem pair17_3 : masks.all (good 17 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_3_3,t17_3_5,t17_3_6,t17_3_9,t17_3_10,t17_3_12,t17_3_17,t17_3_18,t17_3_20,t17_3_24,Bool.true_and]
theorem t17_5_3 : good 17 5 3 = true := by decide +kernel
theorem t17_5_5 : good 17 5 5 = true := by decide +kernel
theorem t17_5_6 : good 17 5 6 = true := by decide +kernel
theorem t17_5_9 : good 17 5 9 = true := by decide +kernel
theorem t17_5_10 : good 17 5 10 = true := by decide +kernel
theorem t17_5_12 : good 17 5 12 = true := by decide +kernel
theorem t17_5_17 : good 17 5 17 = true := by decide +kernel
theorem t17_5_18 : good 17 5 18 = true := by decide +kernel
theorem t17_5_20 : good 17 5 20 = true := by decide +kernel
theorem t17_5_24 : good 17 5 24 = true := by decide +kernel
theorem pair17_5 : masks.all (good 17 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_5_3,t17_5_5,t17_5_6,t17_5_9,t17_5_10,t17_5_12,t17_5_17,t17_5_18,t17_5_20,t17_5_24,Bool.true_and]
theorem t17_6_3 : good 17 6 3 = true := by decide +kernel
theorem t17_6_5 : good 17 6 5 = true := by decide +kernel
theorem t17_6_6 : good 17 6 6 = true := by decide +kernel
theorem t17_6_9 : good 17 6 9 = true := by decide +kernel
theorem t17_6_10 : good 17 6 10 = true := by decide +kernel
theorem t17_6_12 : good 17 6 12 = true := by decide +kernel
theorem t17_6_17 : good 17 6 17 = true := by decide +kernel
theorem t17_6_18 : good 17 6 18 = true := by decide +kernel
theorem t17_6_20 : good 17 6 20 = true := by decide +kernel
theorem t17_6_24 : good 17 6 24 = true := by decide +kernel
theorem pair17_6 : masks.all (good 17 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_6_3,t17_6_5,t17_6_6,t17_6_9,t17_6_10,t17_6_12,t17_6_17,t17_6_18,t17_6_20,t17_6_24,Bool.true_and]
theorem t17_9_3 : good 17 9 3 = true := by decide +kernel
theorem t17_9_5 : good 17 9 5 = true := by decide +kernel
theorem t17_9_6 : good 17 9 6 = true := by decide +kernel
theorem t17_9_9 : good 17 9 9 = true := by decide +kernel
theorem t17_9_10 : good 17 9 10 = true := by decide +kernel
theorem t17_9_12 : good 17 9 12 = true := by decide +kernel
theorem t17_9_17 : good 17 9 17 = true := by decide +kernel
theorem t17_9_18 : good 17 9 18 = true := by decide +kernel
theorem t17_9_20 : good 17 9 20 = true := by decide +kernel
theorem t17_9_24 : good 17 9 24 = true := by decide +kernel
theorem pair17_9 : masks.all (good 17 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_9_3,t17_9_5,t17_9_6,t17_9_9,t17_9_10,t17_9_12,t17_9_17,t17_9_18,t17_9_20,t17_9_24,Bool.true_and]
theorem t17_10_3 : good 17 10 3 = true := by decide +kernel
theorem t17_10_5 : good 17 10 5 = true := by decide +kernel
theorem t17_10_6 : good 17 10 6 = true := by decide +kernel
theorem t17_10_9 : good 17 10 9 = true := by decide +kernel
theorem t17_10_10 : good 17 10 10 = true := by decide +kernel
theorem t17_10_12 : good 17 10 12 = true := by decide +kernel
theorem t17_10_17 : good 17 10 17 = true := by decide +kernel
theorem t17_10_18 : good 17 10 18 = true := by decide +kernel
theorem t17_10_20 : good 17 10 20 = true := by decide +kernel
theorem t17_10_24 : good 17 10 24 = true := by decide +kernel
theorem pair17_10 : masks.all (good 17 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_10_3,t17_10_5,t17_10_6,t17_10_9,t17_10_10,t17_10_12,t17_10_17,t17_10_18,t17_10_20,t17_10_24,Bool.true_and]
theorem t17_12_3 : good 17 12 3 = true := by decide +kernel
theorem t17_12_5 : good 17 12 5 = true := by decide +kernel
theorem t17_12_6 : good 17 12 6 = true := by decide +kernel
theorem t17_12_9 : good 17 12 9 = true := by decide +kernel
theorem t17_12_10 : good 17 12 10 = true := by decide +kernel
theorem t17_12_12 : good 17 12 12 = true := by decide +kernel
theorem t17_12_17 : good 17 12 17 = true := by decide +kernel
theorem t17_12_18 : good 17 12 18 = true := by decide +kernel
theorem t17_12_20 : good 17 12 20 = true := by decide +kernel
theorem t17_12_24 : good 17 12 24 = true := by decide +kernel
theorem pair17_12 : masks.all (good 17 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_12_3,t17_12_5,t17_12_6,t17_12_9,t17_12_10,t17_12_12,t17_12_17,t17_12_18,t17_12_20,t17_12_24,Bool.true_and]
theorem t17_17_3 : good 17 17 3 = true := by decide +kernel
theorem t17_17_5 : good 17 17 5 = true := by decide +kernel
theorem t17_17_6 : good 17 17 6 = true := by decide +kernel
theorem t17_17_9 : good 17 17 9 = true := by decide +kernel
theorem t17_17_10 : good 17 17 10 = true := by decide +kernel
theorem t17_17_12 : good 17 17 12 = true := by decide +kernel
theorem t17_17_17 : good 17 17 17 = true := by decide +kernel
theorem t17_17_18 : good 17 17 18 = true := by decide +kernel
theorem t17_17_20 : good 17 17 20 = true := by decide +kernel
theorem t17_17_24 : good 17 17 24 = true := by decide +kernel
theorem pair17_17 : masks.all (good 17 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_17_3,t17_17_5,t17_17_6,t17_17_9,t17_17_10,t17_17_12,t17_17_17,t17_17_18,t17_17_20,t17_17_24,Bool.true_and]
theorem t17_18_3 : good 17 18 3 = true := by decide +kernel
theorem t17_18_5 : good 17 18 5 = true := by decide +kernel
theorem t17_18_6 : good 17 18 6 = true := by decide +kernel
theorem t17_18_9 : good 17 18 9 = true := by decide +kernel
theorem t17_18_10 : good 17 18 10 = true := by decide +kernel
theorem t17_18_12 : good 17 18 12 = true := by decide +kernel
theorem t17_18_17 : good 17 18 17 = true := by decide +kernel
theorem t17_18_18 : good 17 18 18 = true := by decide +kernel
theorem t17_18_20 : good 17 18 20 = true := by decide +kernel
theorem t17_18_24 : good 17 18 24 = true := by decide +kernel
theorem pair17_18 : masks.all (good 17 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_18_3,t17_18_5,t17_18_6,t17_18_9,t17_18_10,t17_18_12,t17_18_17,t17_18_18,t17_18_20,t17_18_24,Bool.true_and]
theorem t17_20_3 : good 17 20 3 = true := by decide +kernel
theorem t17_20_5 : good 17 20 5 = true := by decide +kernel
theorem t17_20_6 : good 17 20 6 = true := by decide +kernel
theorem t17_20_9 : good 17 20 9 = true := by decide +kernel
theorem t17_20_10 : good 17 20 10 = true := by decide +kernel
theorem t17_20_12 : good 17 20 12 = true := by decide +kernel
theorem t17_20_17 : good 17 20 17 = true := by decide +kernel
theorem t17_20_18 : good 17 20 18 = true := by decide +kernel
theorem t17_20_20 : good 17 20 20 = true := by decide +kernel
theorem t17_20_24 : good 17 20 24 = true := by decide +kernel
theorem pair17_20 : masks.all (good 17 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_20_3,t17_20_5,t17_20_6,t17_20_9,t17_20_10,t17_20_12,t17_20_17,t17_20_18,t17_20_20,t17_20_24,Bool.true_and]
theorem t17_24_3 : good 17 24 3 = true := by decide +kernel
theorem t17_24_5 : good 17 24 5 = true := by decide +kernel
theorem t17_24_6 : good 17 24 6 = true := by decide +kernel
theorem t17_24_9 : good 17 24 9 = true := by decide +kernel
theorem t17_24_10 : good 17 24 10 = true := by decide +kernel
theorem t17_24_12 : good 17 24 12 = true := by decide +kernel
theorem t17_24_17 : good 17 24 17 = true := by decide +kernel
theorem t17_24_18 : good 17 24 18 = true := by decide +kernel
theorem t17_24_20 : good 17 24 20 = true := by decide +kernel
theorem t17_24_24 : good 17 24 24 = true := by decide +kernel
theorem pair17_24 : masks.all (good 17 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t17_24_3,t17_24_5,t17_24_6,t17_24_9,t17_24_10,t17_24_12,t17_24_17,t17_24_18,t17_24_20,t17_24_24,Bool.true_and]
theorem arm17 : masks.all (fun y => masks.all (good 17 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 17 y)) = true
  simp only [List.all_cons,List.all_nil,pair17_3,pair17_5,pair17_6,pair17_9,pair17_10,pair17_12,pair17_17,pair17_18,pair17_20,pair17_24,Bool.true_and]
theorem t18_3_3 : good 18 3 3 = true := by decide +kernel
theorem t18_3_5 : good 18 3 5 = true := by decide +kernel
theorem t18_3_6 : good 18 3 6 = true := by decide +kernel
theorem t18_3_9 : good 18 3 9 = true := by decide +kernel
theorem t18_3_10 : good 18 3 10 = true := by decide +kernel
theorem t18_3_12 : good 18 3 12 = true := by decide +kernel
theorem t18_3_17 : good 18 3 17 = true := by decide +kernel
theorem t18_3_18 : good 18 3 18 = true := by decide +kernel
theorem t18_3_20 : good 18 3 20 = true := by decide +kernel
theorem t18_3_24 : good 18 3 24 = true := by decide +kernel
theorem pair18_3 : masks.all (good 18 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_3_3,t18_3_5,t18_3_6,t18_3_9,t18_3_10,t18_3_12,t18_3_17,t18_3_18,t18_3_20,t18_3_24,Bool.true_and]
theorem t18_5_3 : good 18 5 3 = true := by decide +kernel
theorem t18_5_5 : good 18 5 5 = true := by decide +kernel
theorem t18_5_6 : good 18 5 6 = true := by decide +kernel
theorem t18_5_9 : good 18 5 9 = true := by decide +kernel
theorem t18_5_10 : good 18 5 10 = true := by decide +kernel
theorem t18_5_12 : good 18 5 12 = true := by decide +kernel
theorem t18_5_17 : good 18 5 17 = true := by decide +kernel
theorem t18_5_18 : good 18 5 18 = true := by decide +kernel
theorem t18_5_20 : good 18 5 20 = true := by decide +kernel
theorem t18_5_24 : good 18 5 24 = true := by decide +kernel
theorem pair18_5 : masks.all (good 18 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_5_3,t18_5_5,t18_5_6,t18_5_9,t18_5_10,t18_5_12,t18_5_17,t18_5_18,t18_5_20,t18_5_24,Bool.true_and]
theorem t18_6_3 : good 18 6 3 = true := by decide +kernel
theorem t18_6_5 : good 18 6 5 = true := by decide +kernel
theorem t18_6_6 : good 18 6 6 = true := by decide +kernel
theorem t18_6_9 : good 18 6 9 = true := by decide +kernel
theorem t18_6_10 : good 18 6 10 = true := by decide +kernel
theorem t18_6_12 : good 18 6 12 = true := by decide +kernel
theorem t18_6_17 : good 18 6 17 = true := by decide +kernel
theorem t18_6_18 : good 18 6 18 = true := by decide +kernel
theorem t18_6_20 : good 18 6 20 = true := by decide +kernel
theorem t18_6_24 : good 18 6 24 = true := by decide +kernel
theorem pair18_6 : masks.all (good 18 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_6_3,t18_6_5,t18_6_6,t18_6_9,t18_6_10,t18_6_12,t18_6_17,t18_6_18,t18_6_20,t18_6_24,Bool.true_and]
theorem t18_9_3 : good 18 9 3 = true := by decide +kernel
theorem t18_9_5 : good 18 9 5 = true := by decide +kernel
theorem t18_9_6 : good 18 9 6 = true := by decide +kernel
theorem t18_9_9 : good 18 9 9 = true := by decide +kernel
theorem t18_9_10 : good 18 9 10 = true := by decide +kernel
theorem t18_9_12 : good 18 9 12 = true := by decide +kernel
theorem t18_9_17 : good 18 9 17 = true := by decide +kernel
theorem t18_9_18 : good 18 9 18 = true := by decide +kernel
theorem t18_9_20 : good 18 9 20 = true := by decide +kernel
theorem t18_9_24 : good 18 9 24 = true := by decide +kernel
theorem pair18_9 : masks.all (good 18 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_9_3,t18_9_5,t18_9_6,t18_9_9,t18_9_10,t18_9_12,t18_9_17,t18_9_18,t18_9_20,t18_9_24,Bool.true_and]
theorem t18_10_3 : good 18 10 3 = true := by decide +kernel
theorem t18_10_5 : good 18 10 5 = true := by decide +kernel
theorem t18_10_6 : good 18 10 6 = true := by decide +kernel
theorem t18_10_9 : good 18 10 9 = true := by decide +kernel
theorem t18_10_10 : good 18 10 10 = true := by decide +kernel
theorem t18_10_12 : good 18 10 12 = true := by decide +kernel
theorem t18_10_17 : good 18 10 17 = true := by decide +kernel
theorem t18_10_18 : good 18 10 18 = true := by decide +kernel
theorem t18_10_20 : good 18 10 20 = true := by decide +kernel
theorem t18_10_24 : good 18 10 24 = true := by decide +kernel
theorem pair18_10 : masks.all (good 18 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_10_3,t18_10_5,t18_10_6,t18_10_9,t18_10_10,t18_10_12,t18_10_17,t18_10_18,t18_10_20,t18_10_24,Bool.true_and]
theorem t18_12_3 : good 18 12 3 = true := by decide +kernel
theorem t18_12_5 : good 18 12 5 = true := by decide +kernel
theorem t18_12_6 : good 18 12 6 = true := by decide +kernel
theorem t18_12_9 : good 18 12 9 = true := by decide +kernel
theorem t18_12_10 : good 18 12 10 = true := by decide +kernel
theorem t18_12_12 : good 18 12 12 = true := by decide +kernel
theorem t18_12_17 : good 18 12 17 = true := by decide +kernel
theorem t18_12_18 : good 18 12 18 = true := by decide +kernel
theorem t18_12_20 : good 18 12 20 = true := by decide +kernel
theorem t18_12_24 : good 18 12 24 = true := by decide +kernel
theorem pair18_12 : masks.all (good 18 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_12_3,t18_12_5,t18_12_6,t18_12_9,t18_12_10,t18_12_12,t18_12_17,t18_12_18,t18_12_20,t18_12_24,Bool.true_and]
theorem t18_17_3 : good 18 17 3 = true := by decide +kernel
theorem t18_17_5 : good 18 17 5 = true := by decide +kernel
theorem t18_17_6 : good 18 17 6 = true := by decide +kernel
theorem t18_17_9 : good 18 17 9 = true := by decide +kernel
theorem t18_17_10 : good 18 17 10 = true := by decide +kernel
theorem t18_17_12 : good 18 17 12 = true := by decide +kernel
theorem t18_17_17 : good 18 17 17 = true := by decide +kernel
theorem t18_17_18 : good 18 17 18 = true := by decide +kernel
theorem t18_17_20 : good 18 17 20 = true := by decide +kernel
theorem t18_17_24 : good 18 17 24 = true := by decide +kernel
theorem pair18_17 : masks.all (good 18 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_17_3,t18_17_5,t18_17_6,t18_17_9,t18_17_10,t18_17_12,t18_17_17,t18_17_18,t18_17_20,t18_17_24,Bool.true_and]
theorem t18_18_3 : good 18 18 3 = true := by decide +kernel
theorem t18_18_5 : good 18 18 5 = true := by decide +kernel
theorem t18_18_6 : good 18 18 6 = true := by decide +kernel
theorem t18_18_9 : good 18 18 9 = true := by decide +kernel
theorem t18_18_10 : good 18 18 10 = true := by decide +kernel
theorem t18_18_12 : good 18 18 12 = true := by decide +kernel
theorem t18_18_17 : good 18 18 17 = true := by decide +kernel
theorem t18_18_18 : good 18 18 18 = true := by decide +kernel
theorem t18_18_20 : good 18 18 20 = true := by decide +kernel
theorem t18_18_24 : good 18 18 24 = true := by decide +kernel
theorem pair18_18 : masks.all (good 18 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_18_3,t18_18_5,t18_18_6,t18_18_9,t18_18_10,t18_18_12,t18_18_17,t18_18_18,t18_18_20,t18_18_24,Bool.true_and]
theorem t18_20_3 : good 18 20 3 = true := by decide +kernel
theorem t18_20_5 : good 18 20 5 = true := by decide +kernel
theorem t18_20_6 : good 18 20 6 = true := by decide +kernel
theorem t18_20_9 : good 18 20 9 = true := by decide +kernel
theorem t18_20_10 : good 18 20 10 = true := by decide +kernel
theorem t18_20_12 : good 18 20 12 = true := by decide +kernel
theorem t18_20_17 : good 18 20 17 = true := by decide +kernel
theorem t18_20_18 : good 18 20 18 = true := by decide +kernel
theorem t18_20_20 : good 18 20 20 = true := by decide +kernel
theorem t18_20_24 : good 18 20 24 = true := by decide +kernel
theorem pair18_20 : masks.all (good 18 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_20_3,t18_20_5,t18_20_6,t18_20_9,t18_20_10,t18_20_12,t18_20_17,t18_20_18,t18_20_20,t18_20_24,Bool.true_and]
theorem t18_24_3 : good 18 24 3 = true := by decide +kernel
theorem t18_24_5 : good 18 24 5 = true := by decide +kernel
theorem t18_24_6 : good 18 24 6 = true := by decide +kernel
theorem t18_24_9 : good 18 24 9 = true := by decide +kernel
theorem t18_24_10 : good 18 24 10 = true := by decide +kernel
theorem t18_24_12 : good 18 24 12 = true := by decide +kernel
theorem t18_24_17 : good 18 24 17 = true := by decide +kernel
theorem t18_24_18 : good 18 24 18 = true := by decide +kernel
theorem t18_24_20 : good 18 24 20 = true := by decide +kernel
theorem t18_24_24 : good 18 24 24 = true := by decide +kernel
theorem pair18_24 : masks.all (good 18 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t18_24_3,t18_24_5,t18_24_6,t18_24_9,t18_24_10,t18_24_12,t18_24_17,t18_24_18,t18_24_20,t18_24_24,Bool.true_and]
theorem arm18 : masks.all (fun y => masks.all (good 18 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 18 y)) = true
  simp only [List.all_cons,List.all_nil,pair18_3,pair18_5,pair18_6,pair18_9,pair18_10,pair18_12,pair18_17,pair18_18,pair18_20,pair18_24,Bool.true_and]
theorem t20_3_3 : good 20 3 3 = true := by decide +kernel
theorem t20_3_5 : good 20 3 5 = true := by decide +kernel
theorem t20_3_6 : good 20 3 6 = true := by decide +kernel
theorem t20_3_9 : good 20 3 9 = true := by decide +kernel
theorem t20_3_10 : good 20 3 10 = true := by decide +kernel
theorem t20_3_12 : good 20 3 12 = true := by decide +kernel
theorem t20_3_17 : good 20 3 17 = true := by decide +kernel
theorem t20_3_18 : good 20 3 18 = true := by decide +kernel
theorem t20_3_20 : good 20 3 20 = true := by decide +kernel
theorem t20_3_24 : good 20 3 24 = true := by decide +kernel
theorem pair20_3 : masks.all (good 20 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_3_3,t20_3_5,t20_3_6,t20_3_9,t20_3_10,t20_3_12,t20_3_17,t20_3_18,t20_3_20,t20_3_24,Bool.true_and]
theorem t20_5_3 : good 20 5 3 = true := by decide +kernel
theorem t20_5_5 : good 20 5 5 = true := by decide +kernel
theorem t20_5_6 : good 20 5 6 = true := by decide +kernel
theorem t20_5_9 : good 20 5 9 = true := by decide +kernel
theorem t20_5_10 : good 20 5 10 = true := by decide +kernel
theorem t20_5_12 : good 20 5 12 = true := by decide +kernel
theorem t20_5_17 : good 20 5 17 = true := by decide +kernel
theorem t20_5_18 : good 20 5 18 = true := by decide +kernel
theorem t20_5_20 : good 20 5 20 = true := by decide +kernel
theorem t20_5_24 : good 20 5 24 = true := by decide +kernel
theorem pair20_5 : masks.all (good 20 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_5_3,t20_5_5,t20_5_6,t20_5_9,t20_5_10,t20_5_12,t20_5_17,t20_5_18,t20_5_20,t20_5_24,Bool.true_and]
theorem t20_6_3 : good 20 6 3 = true := by decide +kernel
theorem t20_6_5 : good 20 6 5 = true := by decide +kernel
theorem t20_6_6 : good 20 6 6 = true := by decide +kernel
theorem t20_6_9 : good 20 6 9 = true := by decide +kernel
theorem t20_6_10 : good 20 6 10 = true := by decide +kernel
theorem t20_6_12 : good 20 6 12 = true := by decide +kernel
theorem t20_6_17 : good 20 6 17 = true := by decide +kernel
theorem t20_6_18 : good 20 6 18 = true := by decide +kernel
theorem t20_6_20 : good 20 6 20 = true := by decide +kernel
theorem t20_6_24 : good 20 6 24 = true := by decide +kernel
theorem pair20_6 : masks.all (good 20 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_6_3,t20_6_5,t20_6_6,t20_6_9,t20_6_10,t20_6_12,t20_6_17,t20_6_18,t20_6_20,t20_6_24,Bool.true_and]
theorem t20_9_3 : good 20 9 3 = true := by decide +kernel
theorem t20_9_5 : good 20 9 5 = true := by decide +kernel
theorem t20_9_6 : good 20 9 6 = true := by decide +kernel
theorem t20_9_9 : good 20 9 9 = true := by decide +kernel
theorem t20_9_10 : good 20 9 10 = true := by decide +kernel
theorem t20_9_12 : good 20 9 12 = true := by decide +kernel
theorem t20_9_17 : good 20 9 17 = true := by decide +kernel
theorem t20_9_18 : good 20 9 18 = true := by decide +kernel
theorem t20_9_20 : good 20 9 20 = true := by decide +kernel
theorem t20_9_24 : good 20 9 24 = true := by decide +kernel
theorem pair20_9 : masks.all (good 20 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_9_3,t20_9_5,t20_9_6,t20_9_9,t20_9_10,t20_9_12,t20_9_17,t20_9_18,t20_9_20,t20_9_24,Bool.true_and]
theorem t20_10_3 : good 20 10 3 = true := by decide +kernel
theorem t20_10_5 : good 20 10 5 = true := by decide +kernel
theorem t20_10_6 : good 20 10 6 = true := by decide +kernel
theorem t20_10_9 : good 20 10 9 = true := by decide +kernel
theorem t20_10_10 : good 20 10 10 = true := by decide +kernel
theorem t20_10_12 : good 20 10 12 = true := by decide +kernel
theorem t20_10_17 : good 20 10 17 = true := by decide +kernel
theorem t20_10_18 : good 20 10 18 = true := by decide +kernel
theorem t20_10_20 : good 20 10 20 = true := by decide +kernel
theorem t20_10_24 : good 20 10 24 = true := by decide +kernel
theorem pair20_10 : masks.all (good 20 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_10_3,t20_10_5,t20_10_6,t20_10_9,t20_10_10,t20_10_12,t20_10_17,t20_10_18,t20_10_20,t20_10_24,Bool.true_and]
theorem t20_12_3 : good 20 12 3 = true := by decide +kernel
theorem t20_12_5 : good 20 12 5 = true := by decide +kernel
theorem t20_12_6 : good 20 12 6 = true := by decide +kernel
theorem t20_12_9 : good 20 12 9 = true := by decide +kernel
theorem t20_12_10 : good 20 12 10 = true := by decide +kernel
theorem t20_12_12 : good 20 12 12 = true := by decide +kernel
theorem t20_12_17 : good 20 12 17 = true := by decide +kernel
theorem t20_12_18 : good 20 12 18 = true := by decide +kernel
theorem t20_12_20 : good 20 12 20 = true := by decide +kernel
theorem t20_12_24 : good 20 12 24 = true := by decide +kernel
theorem pair20_12 : masks.all (good 20 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_12_3,t20_12_5,t20_12_6,t20_12_9,t20_12_10,t20_12_12,t20_12_17,t20_12_18,t20_12_20,t20_12_24,Bool.true_and]
theorem t20_17_3 : good 20 17 3 = true := by decide +kernel
theorem t20_17_5 : good 20 17 5 = true := by decide +kernel
theorem t20_17_6 : good 20 17 6 = true := by decide +kernel
theorem t20_17_9 : good 20 17 9 = true := by decide +kernel
theorem t20_17_10 : good 20 17 10 = true := by decide +kernel
theorem t20_17_12 : good 20 17 12 = true := by decide +kernel
theorem t20_17_17 : good 20 17 17 = true := by decide +kernel
theorem t20_17_18 : good 20 17 18 = true := by decide +kernel
theorem t20_17_20 : good 20 17 20 = true := by decide +kernel
theorem t20_17_24 : good 20 17 24 = true := by decide +kernel
theorem pair20_17 : masks.all (good 20 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_17_3,t20_17_5,t20_17_6,t20_17_9,t20_17_10,t20_17_12,t20_17_17,t20_17_18,t20_17_20,t20_17_24,Bool.true_and]
theorem t20_18_3 : good 20 18 3 = true := by decide +kernel
theorem t20_18_5 : good 20 18 5 = true := by decide +kernel
theorem t20_18_6 : good 20 18 6 = true := by decide +kernel
theorem t20_18_9 : good 20 18 9 = true := by decide +kernel
theorem t20_18_10 : good 20 18 10 = true := by decide +kernel
theorem t20_18_12 : good 20 18 12 = true := by decide +kernel
theorem t20_18_17 : good 20 18 17 = true := by decide +kernel
theorem t20_18_18 : good 20 18 18 = true := by decide +kernel
theorem t20_18_20 : good 20 18 20 = true := by decide +kernel
theorem t20_18_24 : good 20 18 24 = true := by decide +kernel
theorem pair20_18 : masks.all (good 20 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_18_3,t20_18_5,t20_18_6,t20_18_9,t20_18_10,t20_18_12,t20_18_17,t20_18_18,t20_18_20,t20_18_24,Bool.true_and]
theorem t20_20_3 : good 20 20 3 = true := by decide +kernel
theorem t20_20_5 : good 20 20 5 = true := by decide +kernel
theorem t20_20_6 : good 20 20 6 = true := by decide +kernel
theorem t20_20_9 : good 20 20 9 = true := by decide +kernel
theorem t20_20_10 : good 20 20 10 = true := by decide +kernel
theorem t20_20_12 : good 20 20 12 = true := by decide +kernel
theorem t20_20_17 : good 20 20 17 = true := by decide +kernel
theorem t20_20_18 : good 20 20 18 = true := by decide +kernel
theorem t20_20_20 : good 20 20 20 = true := by decide +kernel
theorem t20_20_24 : good 20 20 24 = true := by decide +kernel
theorem pair20_20 : masks.all (good 20 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_20_3,t20_20_5,t20_20_6,t20_20_9,t20_20_10,t20_20_12,t20_20_17,t20_20_18,t20_20_20,t20_20_24,Bool.true_and]
theorem t20_24_3 : good 20 24 3 = true := by decide +kernel
theorem t20_24_5 : good 20 24 5 = true := by decide +kernel
theorem t20_24_6 : good 20 24 6 = true := by decide +kernel
theorem t20_24_9 : good 20 24 9 = true := by decide +kernel
theorem t20_24_10 : good 20 24 10 = true := by decide +kernel
theorem t20_24_12 : good 20 24 12 = true := by decide +kernel
theorem t20_24_17 : good 20 24 17 = true := by decide +kernel
theorem t20_24_18 : good 20 24 18 = true := by decide +kernel
theorem t20_24_20 : good 20 24 20 = true := by decide +kernel
theorem t20_24_24 : good 20 24 24 = true := by decide +kernel
theorem pair20_24 : masks.all (good 20 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t20_24_3,t20_24_5,t20_24_6,t20_24_9,t20_24_10,t20_24_12,t20_24_17,t20_24_18,t20_24_20,t20_24_24,Bool.true_and]
theorem arm20 : masks.all (fun y => masks.all (good 20 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 20 y)) = true
  simp only [List.all_cons,List.all_nil,pair20_3,pair20_5,pair20_6,pair20_9,pair20_10,pair20_12,pair20_17,pair20_18,pair20_20,pair20_24,Bool.true_and]
theorem t24_3_3 : good 24 3 3 = true := by decide +kernel
theorem t24_3_5 : good 24 3 5 = true := by decide +kernel
theorem t24_3_6 : good 24 3 6 = true := by decide +kernel
theorem t24_3_9 : good 24 3 9 = true := by decide +kernel
theorem t24_3_10 : good 24 3 10 = true := by decide +kernel
theorem t24_3_12 : good 24 3 12 = true := by decide +kernel
theorem t24_3_17 : good 24 3 17 = true := by decide +kernel
theorem t24_3_18 : good 24 3 18 = true := by decide +kernel
theorem t24_3_20 : good 24 3 20 = true := by decide +kernel
theorem t24_3_24 : good 24 3 24 = true := by decide +kernel
theorem pair24_3 : masks.all (good 24 3) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_3_3,t24_3_5,t24_3_6,t24_3_9,t24_3_10,t24_3_12,t24_3_17,t24_3_18,t24_3_20,t24_3_24,Bool.true_and]
theorem t24_5_3 : good 24 5 3 = true := by decide +kernel
theorem t24_5_5 : good 24 5 5 = true := by decide +kernel
theorem t24_5_6 : good 24 5 6 = true := by decide +kernel
theorem t24_5_9 : good 24 5 9 = true := by decide +kernel
theorem t24_5_10 : good 24 5 10 = true := by decide +kernel
theorem t24_5_12 : good 24 5 12 = true := by decide +kernel
theorem t24_5_17 : good 24 5 17 = true := by decide +kernel
theorem t24_5_18 : good 24 5 18 = true := by decide +kernel
theorem t24_5_20 : good 24 5 20 = true := by decide +kernel
theorem t24_5_24 : good 24 5 24 = true := by decide +kernel
theorem pair24_5 : masks.all (good 24 5) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_5_3,t24_5_5,t24_5_6,t24_5_9,t24_5_10,t24_5_12,t24_5_17,t24_5_18,t24_5_20,t24_5_24,Bool.true_and]
theorem t24_6_3 : good 24 6 3 = true := by decide +kernel
theorem t24_6_5 : good 24 6 5 = true := by decide +kernel
theorem t24_6_6 : good 24 6 6 = true := by decide +kernel
theorem t24_6_9 : good 24 6 9 = true := by decide +kernel
theorem t24_6_10 : good 24 6 10 = true := by decide +kernel
theorem t24_6_12 : good 24 6 12 = true := by decide +kernel
theorem t24_6_17 : good 24 6 17 = true := by decide +kernel
theorem t24_6_18 : good 24 6 18 = true := by decide +kernel
theorem t24_6_20 : good 24 6 20 = true := by decide +kernel
theorem t24_6_24 : good 24 6 24 = true := by decide +kernel
theorem pair24_6 : masks.all (good 24 6) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_6_3,t24_6_5,t24_6_6,t24_6_9,t24_6_10,t24_6_12,t24_6_17,t24_6_18,t24_6_20,t24_6_24,Bool.true_and]
theorem t24_9_3 : good 24 9 3 = true := by decide +kernel
theorem t24_9_5 : good 24 9 5 = true := by decide +kernel
theorem t24_9_6 : good 24 9 6 = true := by decide +kernel
theorem t24_9_9 : good 24 9 9 = true := by decide +kernel
theorem t24_9_10 : good 24 9 10 = true := by decide +kernel
theorem t24_9_12 : good 24 9 12 = true := by decide +kernel
theorem t24_9_17 : good 24 9 17 = true := by decide +kernel
theorem t24_9_18 : good 24 9 18 = true := by decide +kernel
theorem t24_9_20 : good 24 9 20 = true := by decide +kernel
theorem t24_9_24 : good 24 9 24 = true := by decide +kernel
theorem pair24_9 : masks.all (good 24 9) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_9_3,t24_9_5,t24_9_6,t24_9_9,t24_9_10,t24_9_12,t24_9_17,t24_9_18,t24_9_20,t24_9_24,Bool.true_and]
theorem t24_10_3 : good 24 10 3 = true := by decide +kernel
theorem t24_10_5 : good 24 10 5 = true := by decide +kernel
theorem t24_10_6 : good 24 10 6 = true := by decide +kernel
theorem t24_10_9 : good 24 10 9 = true := by decide +kernel
theorem t24_10_10 : good 24 10 10 = true := by decide +kernel
theorem t24_10_12 : good 24 10 12 = true := by decide +kernel
theorem t24_10_17 : good 24 10 17 = true := by decide +kernel
theorem t24_10_18 : good 24 10 18 = true := by decide +kernel
theorem t24_10_20 : good 24 10 20 = true := by decide +kernel
theorem t24_10_24 : good 24 10 24 = true := by decide +kernel
theorem pair24_10 : masks.all (good 24 10) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_10_3,t24_10_5,t24_10_6,t24_10_9,t24_10_10,t24_10_12,t24_10_17,t24_10_18,t24_10_20,t24_10_24,Bool.true_and]
theorem t24_12_3 : good 24 12 3 = true := by decide +kernel
theorem t24_12_5 : good 24 12 5 = true := by decide +kernel
theorem t24_12_6 : good 24 12 6 = true := by decide +kernel
theorem t24_12_9 : good 24 12 9 = true := by decide +kernel
theorem t24_12_10 : good 24 12 10 = true := by decide +kernel
theorem t24_12_12 : good 24 12 12 = true := by decide +kernel
theorem t24_12_17 : good 24 12 17 = true := by decide +kernel
theorem t24_12_18 : good 24 12 18 = true := by decide +kernel
theorem t24_12_20 : good 24 12 20 = true := by decide +kernel
theorem t24_12_24 : good 24 12 24 = true := by decide +kernel
theorem pair24_12 : masks.all (good 24 12) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_12_3,t24_12_5,t24_12_6,t24_12_9,t24_12_10,t24_12_12,t24_12_17,t24_12_18,t24_12_20,t24_12_24,Bool.true_and]
theorem t24_17_3 : good 24 17 3 = true := by decide +kernel
theorem t24_17_5 : good 24 17 5 = true := by decide +kernel
theorem t24_17_6 : good 24 17 6 = true := by decide +kernel
theorem t24_17_9 : good 24 17 9 = true := by decide +kernel
theorem t24_17_10 : good 24 17 10 = true := by decide +kernel
theorem t24_17_12 : good 24 17 12 = true := by decide +kernel
theorem t24_17_17 : good 24 17 17 = true := by decide +kernel
theorem t24_17_18 : good 24 17 18 = true := by decide +kernel
theorem t24_17_20 : good 24 17 20 = true := by decide +kernel
theorem t24_17_24 : good 24 17 24 = true := by decide +kernel
theorem pair24_17 : masks.all (good 24 17) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_17_3,t24_17_5,t24_17_6,t24_17_9,t24_17_10,t24_17_12,t24_17_17,t24_17_18,t24_17_20,t24_17_24,Bool.true_and]
theorem t24_18_3 : good 24 18 3 = true := by decide +kernel
theorem t24_18_5 : good 24 18 5 = true := by decide +kernel
theorem t24_18_6 : good 24 18 6 = true := by decide +kernel
theorem t24_18_9 : good 24 18 9 = true := by decide +kernel
theorem t24_18_10 : good 24 18 10 = true := by decide +kernel
theorem t24_18_12 : good 24 18 12 = true := by decide +kernel
theorem t24_18_17 : good 24 18 17 = true := by decide +kernel
theorem t24_18_18 : good 24 18 18 = true := by decide +kernel
theorem t24_18_20 : good 24 18 20 = true := by decide +kernel
theorem t24_18_24 : good 24 18 24 = true := by decide +kernel
theorem pair24_18 : masks.all (good 24 18) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_18_3,t24_18_5,t24_18_6,t24_18_9,t24_18_10,t24_18_12,t24_18_17,t24_18_18,t24_18_20,t24_18_24,Bool.true_and]
theorem t24_20_3 : good 24 20 3 = true := by decide +kernel
theorem t24_20_5 : good 24 20 5 = true := by decide +kernel
theorem t24_20_6 : good 24 20 6 = true := by decide +kernel
theorem t24_20_9 : good 24 20 9 = true := by decide +kernel
theorem t24_20_10 : good 24 20 10 = true := by decide +kernel
theorem t24_20_12 : good 24 20 12 = true := by decide +kernel
theorem t24_20_17 : good 24 20 17 = true := by decide +kernel
theorem t24_20_18 : good 24 20 18 = true := by decide +kernel
theorem t24_20_20 : good 24 20 20 = true := by decide +kernel
theorem t24_20_24 : good 24 20 24 = true := by decide +kernel
theorem pair24_20 : masks.all (good 24 20) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_20_3,t24_20_5,t24_20_6,t24_20_9,t24_20_10,t24_20_12,t24_20_17,t24_20_18,t24_20_20,t24_20_24,Bool.true_and]
theorem t24_24_3 : good 24 24 3 = true := by decide +kernel
theorem t24_24_5 : good 24 24 5 = true := by decide +kernel
theorem t24_24_6 : good 24 24 6 = true := by decide +kernel
theorem t24_24_9 : good 24 24 9 = true := by decide +kernel
theorem t24_24_10 : good 24 24 10 = true := by decide +kernel
theorem t24_24_12 : good 24 24 12 = true := by decide +kernel
theorem t24_24_17 : good 24 24 17 = true := by decide +kernel
theorem t24_24_18 : good 24 24 18 = true := by decide +kernel
theorem t24_24_20 : good 24 24 20 = true := by decide +kernel
theorem t24_24_24 : good 24 24 24 = true := by decide +kernel
theorem pair24_24 : masks.all (good 24 24) = true := by
  simp only [masks,List.all_cons,List.all_nil,t24_24_3,t24_24_5,t24_24_6,t24_24_9,t24_24_10,t24_24_12,t24_24_17,t24_24_18,t24_24_20,t24_24_24,Bool.true_and]
theorem arm24 : masks.all (fun y => masks.all (good 24 y)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun y => masks.all (good 24 y)) = true
  simp only [List.all_cons,List.all_nil,pair24_3,pair24_5,pair24_6,pair24_9,pair24_10,pair24_12,pair24_17,pair24_18,pair24_20,pair24_24,Bool.true_and]
theorem all_ok : masks.all (fun x => masks.all (fun y => masks.all (good x y))) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List Mask).all (fun x => masks.all (fun y => masks.all (good x y))) = true
  simp only [List.all_cons,List.all_nil,arm3,arm5,arm6,arm9,arm10,arm12,arm17,arm18,arm20,arm24,Bool.true_and]

end PC000657.Edge.PalTest
#print axioms PC000657.Edge.PalTest.all_ok
