module
public import EdgeChildTest
@[expose] public section
namespace PC000657.Edge.Private.Child.C321
open PC000657.Edge.Private
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option Elab.async false
abbrev k := Key 2 1
def U : Fin 3 → ℕ := ![138,134,179]
def bs : List Panel := [
  ⟨0,31,16383,342,8129,244,3023⟩,
  ⟨31,62,16398,219,8229,268,3239⟩,
  ⟨62,77,17265,-34,8469,238,4861⟩,
  ⟨77,93,17171,-45,8369,285,5952⟩,
  ⟨93,101,17514,-147,8476,275,7293⟩,
  ⟨101,109,17603,-195,8482,280,8077⟩,
  ⟨109,117,18672,-437,9004,183,8095⟩,
  ⟨117,125,15420,166,7311,518,8103⟩,
  ⟨125,132,15011,220,7024,580,8114⟩,
  ⟨132,140,14920,230,6946,611,8120⟩,
  ⟨140,144,14861,228,6919,622,8136⟩,
  ⟨144,148,14828,229,6889,636,8141⟩,
  ⟨148,152,14797,230,6859,649,8145⟩,
  ⟨152,156,14928,201,6915,647,8150⟩,
  ⟨156,159,14756,227,6820,670,8157⟩,
  ⟨159,163,14766,222,6808,680,8159⟩,
  ⟨163,167,14714,227,6767,695,8165⟩,
  ⟨167,171,14752,215,6775,701,8196⟩,
  ⟨171,175,14808,201,6793,706,8316⟩,
  ⟨175,179,14864,187,6812,710,8446⟩,
  ⟨179,183,14919,173,6831,715,8587⟩,
  ⟨183,187,15021,155,6877,717,9369⟩,
  ⟨187,190,15018,151,6871,723,9057⟩,
  ⟨190,194,15015,145,6854,732,8656⟩,
  ⟨194,198,14945,149,6786,749,8292⟩,
  ⟨198,202,14970,138,6727,765,7961⟩,
  ⟨202,206,14990,127,6699,776,7668⟩,
  ⟨206,210,15030,114,6671,786,7415⟩,
  ⟨210,214,14998,112,6622,800,7204⟩,
  ⟨214,218,15182,75,6647,801,7107⟩,
  ⟨218,222,15180,68,6583,818,7188⟩,
  ⟨222,226,14888,108,6483,840,7351⟩,
  ⟨226,230,14857,106,6451,851,7492⟩,
  ⟨230,234,14826,103,6420,862,7638⟩,
  ⟨234,242,14807,99,6359,887,7798⟩,
  ⟨242,250,14866,75,6338,901,8067⟩,
  ⟨250,257,14800,71,6286,919,8696⟩,
  ⟨257,265,14893,43,6277,930,8321⟩,
  ⟨265,281,14773,48,6109,983,8331⟩,
  ⟨281,296,14684,31,6076,1003,8371⟩,
  ⟨296,312,14716,-1,5793,1062,8404⟩,
  ⟨312,343,19846,-396,13402,555,8344⟩,
  ⟨343,375,21793,1337,60000,30000,8743⟩,
  ⟨375,500,17066,-514,60000,30000,8689⟩,
  ⟨500,1000,11398,-10214,6936,30000,9925⟩]
theorem covered : chain 0 bs = true := by decide +kernel
theorem t7_3_3 : pairs.all (test k U bs 7 3 3) = true := by decide +kernel
theorem t7_3_5 : pairs.all (test k U bs 7 3 5) = true := by decide +kernel
theorem t7_3_6 : pairs.all (test k U bs 7 3 6) = true := by decide +kernel
theorem t7_3_9 : pairs.all (test k U bs 7 3 9) = true := by decide +kernel
theorem t7_3_10 : pairs.all (test k U bs 7 3 10) = true := by decide +kernel
theorem t7_3_12 : pairs.all (test k U bs 7 3 12) = true := by decide +kernel
theorem t7_3_17 : pairs.all (test k U bs 7 3 17) = true := by decide +kernel
theorem t7_3_18 : pairs.all (test k U bs 7 3 18) = true := by decide +kernel
theorem t7_3_20 : pairs.all (test k U bs 7 3 20) = true := by decide +kernel
theorem t7_3_24 : pairs.all (test k U bs 7 3 24) = true := by decide +kernel
theorem block7_3 : pairs.all (fun b => pairs.all (test k U bs 7 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 3 b)) = true
  simp only [List.all_cons,List.all_nil,t7_3_3,t7_3_5,t7_3_6,t7_3_9,t7_3_10,t7_3_12,t7_3_17,t7_3_18,t7_3_20,t7_3_24,Bool.true_and]
theorem t7_5_3 : pairs.all (test k U bs 7 5 3) = true := by decide +kernel
theorem t7_5_5 : pairs.all (test k U bs 7 5 5) = true := by decide +kernel
theorem t7_5_6 : pairs.all (test k U bs 7 5 6) = true := by decide +kernel
theorem t7_5_9 : pairs.all (test k U bs 7 5 9) = true := by decide +kernel
theorem t7_5_10 : pairs.all (test k U bs 7 5 10) = true := by decide +kernel
theorem t7_5_12 : pairs.all (test k U bs 7 5 12) = true := by decide +kernel
theorem t7_5_17 : pairs.all (test k U bs 7 5 17) = true := by decide +kernel
theorem t7_5_18 : pairs.all (test k U bs 7 5 18) = true := by decide +kernel
theorem t7_5_20 : pairs.all (test k U bs 7 5 20) = true := by decide +kernel
theorem t7_5_24 : pairs.all (test k U bs 7 5 24) = true := by decide +kernel
theorem block7_5 : pairs.all (fun b => pairs.all (test k U bs 7 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 5 b)) = true
  simp only [List.all_cons,List.all_nil,t7_5_3,t7_5_5,t7_5_6,t7_5_9,t7_5_10,t7_5_12,t7_5_17,t7_5_18,t7_5_20,t7_5_24,Bool.true_and]
theorem t7_6_3 : pairs.all (test k U bs 7 6 3) = true := by decide +kernel
theorem t7_6_5 : pairs.all (test k U bs 7 6 5) = true := by decide +kernel
theorem t7_6_6 : pairs.all (test k U bs 7 6 6) = true := by decide +kernel
theorem t7_6_9 : pairs.all (test k U bs 7 6 9) = true := by decide +kernel
theorem t7_6_10 : pairs.all (test k U bs 7 6 10) = true := by decide +kernel
theorem t7_6_12 : pairs.all (test k U bs 7 6 12) = true := by decide +kernel
theorem t7_6_17 : pairs.all (test k U bs 7 6 17) = true := by decide +kernel
theorem t7_6_18 : pairs.all (test k U bs 7 6 18) = true := by decide +kernel
theorem t7_6_20 : pairs.all (test k U bs 7 6 20) = true := by decide +kernel
theorem t7_6_24 : pairs.all (test k U bs 7 6 24) = true := by decide +kernel
theorem block7_6 : pairs.all (fun b => pairs.all (test k U bs 7 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 6 b)) = true
  simp only [List.all_cons,List.all_nil,t7_6_3,t7_6_5,t7_6_6,t7_6_9,t7_6_10,t7_6_12,t7_6_17,t7_6_18,t7_6_20,t7_6_24,Bool.true_and]
theorem t7_9_3 : pairs.all (test k U bs 7 9 3) = true := by decide +kernel
theorem t7_9_5 : pairs.all (test k U bs 7 9 5) = true := by decide +kernel
theorem t7_9_6 : pairs.all (test k U bs 7 9 6) = true := by decide +kernel
theorem t7_9_9 : pairs.all (test k U bs 7 9 9) = true := by decide +kernel
theorem t7_9_10 : pairs.all (test k U bs 7 9 10) = true := by decide +kernel
theorem t7_9_12 : pairs.all (test k U bs 7 9 12) = true := by decide +kernel
theorem t7_9_17 : pairs.all (test k U bs 7 9 17) = true := by decide +kernel
theorem t7_9_18 : pairs.all (test k U bs 7 9 18) = true := by decide +kernel
theorem t7_9_20 : pairs.all (test k U bs 7 9 20) = true := by decide +kernel
theorem t7_9_24 : pairs.all (test k U bs 7 9 24) = true := by decide +kernel
theorem block7_9 : pairs.all (fun b => pairs.all (test k U bs 7 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 9 b)) = true
  simp only [List.all_cons,List.all_nil,t7_9_3,t7_9_5,t7_9_6,t7_9_9,t7_9_10,t7_9_12,t7_9_17,t7_9_18,t7_9_20,t7_9_24,Bool.true_and]
theorem t7_10_3 : pairs.all (test k U bs 7 10 3) = true := by decide +kernel
theorem t7_10_5 : pairs.all (test k U bs 7 10 5) = true := by decide +kernel
theorem t7_10_6 : pairs.all (test k U bs 7 10 6) = true := by decide +kernel
theorem t7_10_9 : pairs.all (test k U bs 7 10 9) = true := by decide +kernel
theorem t7_10_10 : pairs.all (test k U bs 7 10 10) = true := by decide +kernel
theorem t7_10_12 : pairs.all (test k U bs 7 10 12) = true := by decide +kernel
theorem t7_10_17 : pairs.all (test k U bs 7 10 17) = true := by decide +kernel
theorem t7_10_18 : pairs.all (test k U bs 7 10 18) = true := by decide +kernel
theorem t7_10_20 : pairs.all (test k U bs 7 10 20) = true := by decide +kernel
theorem t7_10_24 : pairs.all (test k U bs 7 10 24) = true := by decide +kernel
theorem block7_10 : pairs.all (fun b => pairs.all (test k U bs 7 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 10 b)) = true
  simp only [List.all_cons,List.all_nil,t7_10_3,t7_10_5,t7_10_6,t7_10_9,t7_10_10,t7_10_12,t7_10_17,t7_10_18,t7_10_20,t7_10_24,Bool.true_and]
theorem t7_12_3 : pairs.all (test k U bs 7 12 3) = true := by decide +kernel
theorem t7_12_5 : pairs.all (test k U bs 7 12 5) = true := by decide +kernel
theorem t7_12_6 : pairs.all (test k U bs 7 12 6) = true := by decide +kernel
theorem t7_12_9 : pairs.all (test k U bs 7 12 9) = true := by decide +kernel
theorem t7_12_10 : pairs.all (test k U bs 7 12 10) = true := by decide +kernel
theorem t7_12_12 : pairs.all (test k U bs 7 12 12) = true := by decide +kernel
theorem t7_12_17 : pairs.all (test k U bs 7 12 17) = true := by decide +kernel
theorem t7_12_18 : pairs.all (test k U bs 7 12 18) = true := by decide +kernel
theorem t7_12_20 : pairs.all (test k U bs 7 12 20) = true := by decide +kernel
theorem t7_12_24 : pairs.all (test k U bs 7 12 24) = true := by decide +kernel
theorem block7_12 : pairs.all (fun b => pairs.all (test k U bs 7 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 12 b)) = true
  simp only [List.all_cons,List.all_nil,t7_12_3,t7_12_5,t7_12_6,t7_12_9,t7_12_10,t7_12_12,t7_12_17,t7_12_18,t7_12_20,t7_12_24,Bool.true_and]
theorem t7_17_3 : pairs.all (test k U bs 7 17 3) = true := by decide +kernel
theorem t7_17_5 : pairs.all (test k U bs 7 17 5) = true := by decide +kernel
theorem t7_17_6 : pairs.all (test k U bs 7 17 6) = true := by decide +kernel
theorem t7_17_9 : pairs.all (test k U bs 7 17 9) = true := by decide +kernel
theorem t7_17_10 : pairs.all (test k U bs 7 17 10) = true := by decide +kernel
theorem t7_17_12 : pairs.all (test k U bs 7 17 12) = true := by decide +kernel
theorem t7_17_17 : pairs.all (test k U bs 7 17 17) = true := by decide +kernel
theorem t7_17_18 : pairs.all (test k U bs 7 17 18) = true := by decide +kernel
theorem t7_17_20 : pairs.all (test k U bs 7 17 20) = true := by decide +kernel
theorem t7_17_24 : pairs.all (test k U bs 7 17 24) = true := by decide +kernel
theorem block7_17 : pairs.all (fun b => pairs.all (test k U bs 7 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 17 b)) = true
  simp only [List.all_cons,List.all_nil,t7_17_3,t7_17_5,t7_17_6,t7_17_9,t7_17_10,t7_17_12,t7_17_17,t7_17_18,t7_17_20,t7_17_24,Bool.true_and]
theorem t7_18_3 : pairs.all (test k U bs 7 18 3) = true := by decide +kernel
theorem t7_18_5 : pairs.all (test k U bs 7 18 5) = true := by decide +kernel
theorem t7_18_6 : pairs.all (test k U bs 7 18 6) = true := by decide +kernel
theorem t7_18_9 : pairs.all (test k U bs 7 18 9) = true := by decide +kernel
theorem t7_18_10 : pairs.all (test k U bs 7 18 10) = true := by decide +kernel
theorem t7_18_12 : pairs.all (test k U bs 7 18 12) = true := by decide +kernel
theorem t7_18_17 : pairs.all (test k U bs 7 18 17) = true := by decide +kernel
theorem t7_18_18 : pairs.all (test k U bs 7 18 18) = true := by decide +kernel
theorem t7_18_20 : pairs.all (test k U bs 7 18 20) = true := by decide +kernel
theorem t7_18_24 : pairs.all (test k U bs 7 18 24) = true := by decide +kernel
theorem block7_18 : pairs.all (fun b => pairs.all (test k U bs 7 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 18 b)) = true
  simp only [List.all_cons,List.all_nil,t7_18_3,t7_18_5,t7_18_6,t7_18_9,t7_18_10,t7_18_12,t7_18_17,t7_18_18,t7_18_20,t7_18_24,Bool.true_and]
theorem t7_20_3 : pairs.all (test k U bs 7 20 3) = true := by decide +kernel
theorem t7_20_5 : pairs.all (test k U bs 7 20 5) = true := by decide +kernel
theorem t7_20_6 : pairs.all (test k U bs 7 20 6) = true := by decide +kernel
theorem t7_20_9 : pairs.all (test k U bs 7 20 9) = true := by decide +kernel
theorem t7_20_10 : pairs.all (test k U bs 7 20 10) = true := by decide +kernel
theorem t7_20_12 : pairs.all (test k U bs 7 20 12) = true := by decide +kernel
theorem t7_20_17 : pairs.all (test k U bs 7 20 17) = true := by decide +kernel
theorem t7_20_18 : pairs.all (test k U bs 7 20 18) = true := by decide +kernel
theorem t7_20_20 : pairs.all (test k U bs 7 20 20) = true := by decide +kernel
theorem t7_20_24 : pairs.all (test k U bs 7 20 24) = true := by decide +kernel
theorem block7_20 : pairs.all (fun b => pairs.all (test k U bs 7 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 20 b)) = true
  simp only [List.all_cons,List.all_nil,t7_20_3,t7_20_5,t7_20_6,t7_20_9,t7_20_10,t7_20_12,t7_20_17,t7_20_18,t7_20_20,t7_20_24,Bool.true_and]
theorem t7_24_3 : pairs.all (test k U bs 7 24 3) = true := by decide +kernel
theorem t7_24_5 : pairs.all (test k U bs 7 24 5) = true := by decide +kernel
theorem t7_24_6 : pairs.all (test k U bs 7 24 6) = true := by decide +kernel
theorem t7_24_9 : pairs.all (test k U bs 7 24 9) = true := by decide +kernel
theorem t7_24_10 : pairs.all (test k U bs 7 24 10) = true := by decide +kernel
theorem t7_24_12 : pairs.all (test k U bs 7 24 12) = true := by decide +kernel
theorem t7_24_17 : pairs.all (test k U bs 7 24 17) = true := by decide +kernel
theorem t7_24_18 : pairs.all (test k U bs 7 24 18) = true := by decide +kernel
theorem t7_24_20 : pairs.all (test k U bs 7 24 20) = true := by decide +kernel
theorem t7_24_24 : pairs.all (test k U bs 7 24 24) = true := by decide +kernel
theorem block7_24 : pairs.all (fun b => pairs.all (test k U bs 7 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 7 24 b)) = true
  simp only [List.all_cons,List.all_nil,t7_24_3,t7_24_5,t7_24_6,t7_24_9,t7_24_10,t7_24_12,t7_24_17,t7_24_18,t7_24_20,t7_24_24,Bool.true_and]
theorem slab7 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 7 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 7 a b)) = true
  simp only [List.all_cons,List.all_nil,block7_3,block7_5,block7_6,block7_9,block7_10,block7_12,block7_17,block7_18,block7_20,block7_24,Bool.true_and]
theorem t11_3_3 : pairs.all (test k U bs 11 3 3) = true := by decide +kernel
theorem t11_3_5 : pairs.all (test k U bs 11 3 5) = true := by decide +kernel
theorem t11_3_6 : pairs.all (test k U bs 11 3 6) = true := by decide +kernel
theorem t11_3_9 : pairs.all (test k U bs 11 3 9) = true := by decide +kernel
theorem t11_3_10 : pairs.all (test k U bs 11 3 10) = true := by decide +kernel
theorem t11_3_12 : pairs.all (test k U bs 11 3 12) = true := by decide +kernel
theorem t11_3_17 : pairs.all (test k U bs 11 3 17) = true := by decide +kernel
theorem t11_3_18 : pairs.all (test k U bs 11 3 18) = true := by decide +kernel
theorem t11_3_20 : pairs.all (test k U bs 11 3 20) = true := by decide +kernel
theorem t11_3_24 : pairs.all (test k U bs 11 3 24) = true := by decide +kernel
theorem block11_3 : pairs.all (fun b => pairs.all (test k U bs 11 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 3 b)) = true
  simp only [List.all_cons,List.all_nil,t11_3_3,t11_3_5,t11_3_6,t11_3_9,t11_3_10,t11_3_12,t11_3_17,t11_3_18,t11_3_20,t11_3_24,Bool.true_and]
theorem t11_5_3 : pairs.all (test k U bs 11 5 3) = true := by decide +kernel
theorem t11_5_5 : pairs.all (test k U bs 11 5 5) = true := by decide +kernel
theorem t11_5_6 : pairs.all (test k U bs 11 5 6) = true := by decide +kernel
theorem t11_5_9 : pairs.all (test k U bs 11 5 9) = true := by decide +kernel
theorem t11_5_10 : pairs.all (test k U bs 11 5 10) = true := by decide +kernel
theorem t11_5_12 : pairs.all (test k U bs 11 5 12) = true := by decide +kernel
theorem t11_5_17 : pairs.all (test k U bs 11 5 17) = true := by decide +kernel
theorem t11_5_18 : pairs.all (test k U bs 11 5 18) = true := by decide +kernel
theorem t11_5_20 : pairs.all (test k U bs 11 5 20) = true := by decide +kernel
theorem t11_5_24 : pairs.all (test k U bs 11 5 24) = true := by decide +kernel
theorem block11_5 : pairs.all (fun b => pairs.all (test k U bs 11 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 5 b)) = true
  simp only [List.all_cons,List.all_nil,t11_5_3,t11_5_5,t11_5_6,t11_5_9,t11_5_10,t11_5_12,t11_5_17,t11_5_18,t11_5_20,t11_5_24,Bool.true_and]
theorem t11_6_3 : pairs.all (test k U bs 11 6 3) = true := by decide +kernel
theorem t11_6_5 : pairs.all (test k U bs 11 6 5) = true := by decide +kernel
theorem t11_6_6 : pairs.all (test k U bs 11 6 6) = true := by decide +kernel
theorem t11_6_9 : pairs.all (test k U bs 11 6 9) = true := by decide +kernel
theorem t11_6_10 : pairs.all (test k U bs 11 6 10) = true := by decide +kernel
theorem t11_6_12 : pairs.all (test k U bs 11 6 12) = true := by decide +kernel
theorem t11_6_17 : pairs.all (test k U bs 11 6 17) = true := by decide +kernel
theorem t11_6_18 : pairs.all (test k U bs 11 6 18) = true := by decide +kernel
theorem t11_6_20 : pairs.all (test k U bs 11 6 20) = true := by decide +kernel
theorem t11_6_24 : pairs.all (test k U bs 11 6 24) = true := by decide +kernel
theorem block11_6 : pairs.all (fun b => pairs.all (test k U bs 11 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 6 b)) = true
  simp only [List.all_cons,List.all_nil,t11_6_3,t11_6_5,t11_6_6,t11_6_9,t11_6_10,t11_6_12,t11_6_17,t11_6_18,t11_6_20,t11_6_24,Bool.true_and]
theorem t11_9_3 : pairs.all (test k U bs 11 9 3) = true := by decide +kernel
theorem t11_9_5 : pairs.all (test k U bs 11 9 5) = true := by decide +kernel
theorem t11_9_6 : pairs.all (test k U bs 11 9 6) = true := by decide +kernel
theorem t11_9_9 : pairs.all (test k U bs 11 9 9) = true := by decide +kernel
theorem t11_9_10 : pairs.all (test k U bs 11 9 10) = true := by decide +kernel
theorem t11_9_12 : pairs.all (test k U bs 11 9 12) = true := by decide +kernel
theorem t11_9_17 : pairs.all (test k U bs 11 9 17) = true := by decide +kernel
theorem t11_9_18 : pairs.all (test k U bs 11 9 18) = true := by decide +kernel
theorem t11_9_20 : pairs.all (test k U bs 11 9 20) = true := by decide +kernel
theorem t11_9_24 : pairs.all (test k U bs 11 9 24) = true := by decide +kernel
theorem block11_9 : pairs.all (fun b => pairs.all (test k U bs 11 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 9 b)) = true
  simp only [List.all_cons,List.all_nil,t11_9_3,t11_9_5,t11_9_6,t11_9_9,t11_9_10,t11_9_12,t11_9_17,t11_9_18,t11_9_20,t11_9_24,Bool.true_and]
theorem t11_10_3 : pairs.all (test k U bs 11 10 3) = true := by decide +kernel
theorem t11_10_5 : pairs.all (test k U bs 11 10 5) = true := by decide +kernel
theorem t11_10_6 : pairs.all (test k U bs 11 10 6) = true := by decide +kernel
theorem t11_10_9 : pairs.all (test k U bs 11 10 9) = true := by decide +kernel
theorem t11_10_10 : pairs.all (test k U bs 11 10 10) = true := by decide +kernel
theorem t11_10_12 : pairs.all (test k U bs 11 10 12) = true := by decide +kernel
theorem t11_10_17 : pairs.all (test k U bs 11 10 17) = true := by decide +kernel
theorem t11_10_18 : pairs.all (test k U bs 11 10 18) = true := by decide +kernel
theorem t11_10_20 : pairs.all (test k U bs 11 10 20) = true := by decide +kernel
theorem t11_10_24 : pairs.all (test k U bs 11 10 24) = true := by decide +kernel
theorem block11_10 : pairs.all (fun b => pairs.all (test k U bs 11 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 10 b)) = true
  simp only [List.all_cons,List.all_nil,t11_10_3,t11_10_5,t11_10_6,t11_10_9,t11_10_10,t11_10_12,t11_10_17,t11_10_18,t11_10_20,t11_10_24,Bool.true_and]
theorem t11_12_3 : pairs.all (test k U bs 11 12 3) = true := by decide +kernel
theorem t11_12_5 : pairs.all (test k U bs 11 12 5) = true := by decide +kernel
theorem t11_12_6 : pairs.all (test k U bs 11 12 6) = true := by decide +kernel
theorem t11_12_9 : pairs.all (test k U bs 11 12 9) = true := by decide +kernel
theorem t11_12_10 : pairs.all (test k U bs 11 12 10) = true := by decide +kernel
theorem t11_12_12 : pairs.all (test k U bs 11 12 12) = true := by decide +kernel
theorem t11_12_17 : pairs.all (test k U bs 11 12 17) = true := by decide +kernel
theorem t11_12_18 : pairs.all (test k U bs 11 12 18) = true := by decide +kernel
theorem t11_12_20 : pairs.all (test k U bs 11 12 20) = true := by decide +kernel
theorem t11_12_24 : pairs.all (test k U bs 11 12 24) = true := by decide +kernel
theorem block11_12 : pairs.all (fun b => pairs.all (test k U bs 11 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 12 b)) = true
  simp only [List.all_cons,List.all_nil,t11_12_3,t11_12_5,t11_12_6,t11_12_9,t11_12_10,t11_12_12,t11_12_17,t11_12_18,t11_12_20,t11_12_24,Bool.true_and]
theorem t11_17_3 : pairs.all (test k U bs 11 17 3) = true := by decide +kernel
theorem t11_17_5 : pairs.all (test k U bs 11 17 5) = true := by decide +kernel
theorem t11_17_6 : pairs.all (test k U bs 11 17 6) = true := by decide +kernel
theorem t11_17_9 : pairs.all (test k U bs 11 17 9) = true := by decide +kernel
theorem t11_17_10 : pairs.all (test k U bs 11 17 10) = true := by decide +kernel
theorem t11_17_12 : pairs.all (test k U bs 11 17 12) = true := by decide +kernel
theorem t11_17_17 : pairs.all (test k U bs 11 17 17) = true := by decide +kernel
theorem t11_17_18 : pairs.all (test k U bs 11 17 18) = true := by decide +kernel
theorem t11_17_20 : pairs.all (test k U bs 11 17 20) = true := by decide +kernel
theorem t11_17_24 : pairs.all (test k U bs 11 17 24) = true := by decide +kernel
theorem block11_17 : pairs.all (fun b => pairs.all (test k U bs 11 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 17 b)) = true
  simp only [List.all_cons,List.all_nil,t11_17_3,t11_17_5,t11_17_6,t11_17_9,t11_17_10,t11_17_12,t11_17_17,t11_17_18,t11_17_20,t11_17_24,Bool.true_and]
theorem t11_18_3 : pairs.all (test k U bs 11 18 3) = true := by decide +kernel
theorem t11_18_5 : pairs.all (test k U bs 11 18 5) = true := by decide +kernel
theorem t11_18_6 : pairs.all (test k U bs 11 18 6) = true := by decide +kernel
theorem t11_18_9 : pairs.all (test k U bs 11 18 9) = true := by decide +kernel
theorem t11_18_10 : pairs.all (test k U bs 11 18 10) = true := by decide +kernel
theorem t11_18_12 : pairs.all (test k U bs 11 18 12) = true := by decide +kernel
theorem t11_18_17 : pairs.all (test k U bs 11 18 17) = true := by decide +kernel
theorem t11_18_18 : pairs.all (test k U bs 11 18 18) = true := by decide +kernel
theorem t11_18_20 : pairs.all (test k U bs 11 18 20) = true := by decide +kernel
theorem t11_18_24 : pairs.all (test k U bs 11 18 24) = true := by decide +kernel
theorem block11_18 : pairs.all (fun b => pairs.all (test k U bs 11 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 18 b)) = true
  simp only [List.all_cons,List.all_nil,t11_18_3,t11_18_5,t11_18_6,t11_18_9,t11_18_10,t11_18_12,t11_18_17,t11_18_18,t11_18_20,t11_18_24,Bool.true_and]
theorem t11_20_3 : pairs.all (test k U bs 11 20 3) = true := by decide +kernel
theorem t11_20_5 : pairs.all (test k U bs 11 20 5) = true := by decide +kernel
theorem t11_20_6 : pairs.all (test k U bs 11 20 6) = true := by decide +kernel
theorem t11_20_9 : pairs.all (test k U bs 11 20 9) = true := by decide +kernel
theorem t11_20_10 : pairs.all (test k U bs 11 20 10) = true := by decide +kernel
theorem t11_20_12 : pairs.all (test k U bs 11 20 12) = true := by decide +kernel
theorem t11_20_17 : pairs.all (test k U bs 11 20 17) = true := by decide +kernel
theorem t11_20_18 : pairs.all (test k U bs 11 20 18) = true := by decide +kernel
theorem t11_20_20 : pairs.all (test k U bs 11 20 20) = true := by decide +kernel
theorem t11_20_24 : pairs.all (test k U bs 11 20 24) = true := by decide +kernel
theorem block11_20 : pairs.all (fun b => pairs.all (test k U bs 11 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 20 b)) = true
  simp only [List.all_cons,List.all_nil,t11_20_3,t11_20_5,t11_20_6,t11_20_9,t11_20_10,t11_20_12,t11_20_17,t11_20_18,t11_20_20,t11_20_24,Bool.true_and]
theorem t11_24_3 : pairs.all (test k U bs 11 24 3) = true := by decide +kernel
theorem t11_24_5 : pairs.all (test k U bs 11 24 5) = true := by decide +kernel
theorem t11_24_6 : pairs.all (test k U bs 11 24 6) = true := by decide +kernel
theorem t11_24_9 : pairs.all (test k U bs 11 24 9) = true := by decide +kernel
theorem t11_24_10 : pairs.all (test k U bs 11 24 10) = true := by decide +kernel
theorem t11_24_12 : pairs.all (test k U bs 11 24 12) = true := by decide +kernel
theorem t11_24_17 : pairs.all (test k U bs 11 24 17) = true := by decide +kernel
theorem t11_24_18 : pairs.all (test k U bs 11 24 18) = true := by decide +kernel
theorem t11_24_20 : pairs.all (test k U bs 11 24 20) = true := by decide +kernel
theorem t11_24_24 : pairs.all (test k U bs 11 24 24) = true := by decide +kernel
theorem block11_24 : pairs.all (fun b => pairs.all (test k U bs 11 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 11 24 b)) = true
  simp only [List.all_cons,List.all_nil,t11_24_3,t11_24_5,t11_24_6,t11_24_9,t11_24_10,t11_24_12,t11_24_17,t11_24_18,t11_24_20,t11_24_24,Bool.true_and]
theorem slab11 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 11 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 11 a b)) = true
  simp only [List.all_cons,List.all_nil,block11_3,block11_5,block11_6,block11_9,block11_10,block11_12,block11_17,block11_18,block11_20,block11_24,Bool.true_and]
theorem t13_3_3 : pairs.all (test k U bs 13 3 3) = true := by decide +kernel
theorem t13_3_5 : pairs.all (test k U bs 13 3 5) = true := by decide +kernel
theorem t13_3_6 : pairs.all (test k U bs 13 3 6) = true := by decide +kernel
theorem t13_3_9 : pairs.all (test k U bs 13 3 9) = true := by decide +kernel
theorem t13_3_10 : pairs.all (test k U bs 13 3 10) = true := by decide +kernel
theorem t13_3_12 : pairs.all (test k U bs 13 3 12) = true := by decide +kernel
theorem t13_3_17 : pairs.all (test k U bs 13 3 17) = true := by decide +kernel
theorem t13_3_18 : pairs.all (test k U bs 13 3 18) = true := by decide +kernel
theorem t13_3_20 : pairs.all (test k U bs 13 3 20) = true := by decide +kernel
theorem t13_3_24 : pairs.all (test k U bs 13 3 24) = true := by decide +kernel
theorem block13_3 : pairs.all (fun b => pairs.all (test k U bs 13 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 3 b)) = true
  simp only [List.all_cons,List.all_nil,t13_3_3,t13_3_5,t13_3_6,t13_3_9,t13_3_10,t13_3_12,t13_3_17,t13_3_18,t13_3_20,t13_3_24,Bool.true_and]
theorem t13_5_3 : pairs.all (test k U bs 13 5 3) = true := by decide +kernel
theorem t13_5_5 : pairs.all (test k U bs 13 5 5) = true := by decide +kernel
theorem t13_5_6 : pairs.all (test k U bs 13 5 6) = true := by decide +kernel
theorem t13_5_9 : pairs.all (test k U bs 13 5 9) = true := by decide +kernel
theorem t13_5_10 : pairs.all (test k U bs 13 5 10) = true := by decide +kernel
theorem t13_5_12 : pairs.all (test k U bs 13 5 12) = true := by decide +kernel
theorem t13_5_17 : pairs.all (test k U bs 13 5 17) = true := by decide +kernel
theorem t13_5_18 : pairs.all (test k U bs 13 5 18) = true := by decide +kernel
theorem t13_5_20 : pairs.all (test k U bs 13 5 20) = true := by decide +kernel
theorem t13_5_24 : pairs.all (test k U bs 13 5 24) = true := by decide +kernel
theorem block13_5 : pairs.all (fun b => pairs.all (test k U bs 13 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 5 b)) = true
  simp only [List.all_cons,List.all_nil,t13_5_3,t13_5_5,t13_5_6,t13_5_9,t13_5_10,t13_5_12,t13_5_17,t13_5_18,t13_5_20,t13_5_24,Bool.true_and]
theorem t13_6_3 : pairs.all (test k U bs 13 6 3) = true := by decide +kernel
theorem t13_6_5 : pairs.all (test k U bs 13 6 5) = true := by decide +kernel
theorem t13_6_6 : pairs.all (test k U bs 13 6 6) = true := by decide +kernel
theorem t13_6_9 : pairs.all (test k U bs 13 6 9) = true := by decide +kernel
theorem t13_6_10 : pairs.all (test k U bs 13 6 10) = true := by decide +kernel
theorem t13_6_12 : pairs.all (test k U bs 13 6 12) = true := by decide +kernel
theorem t13_6_17 : pairs.all (test k U bs 13 6 17) = true := by decide +kernel
theorem t13_6_18 : pairs.all (test k U bs 13 6 18) = true := by decide +kernel
theorem t13_6_20 : pairs.all (test k U bs 13 6 20) = true := by decide +kernel
theorem t13_6_24 : pairs.all (test k U bs 13 6 24) = true := by decide +kernel
theorem block13_6 : pairs.all (fun b => pairs.all (test k U bs 13 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 6 b)) = true
  simp only [List.all_cons,List.all_nil,t13_6_3,t13_6_5,t13_6_6,t13_6_9,t13_6_10,t13_6_12,t13_6_17,t13_6_18,t13_6_20,t13_6_24,Bool.true_and]
theorem t13_9_3 : pairs.all (test k U bs 13 9 3) = true := by decide +kernel
theorem t13_9_5 : pairs.all (test k U bs 13 9 5) = true := by decide +kernel
theorem t13_9_6 : pairs.all (test k U bs 13 9 6) = true := by decide +kernel
theorem t13_9_9 : pairs.all (test k U bs 13 9 9) = true := by decide +kernel
theorem t13_9_10 : pairs.all (test k U bs 13 9 10) = true := by decide +kernel
theorem t13_9_12 : pairs.all (test k U bs 13 9 12) = true := by decide +kernel
theorem t13_9_17 : pairs.all (test k U bs 13 9 17) = true := by decide +kernel
theorem t13_9_18 : pairs.all (test k U bs 13 9 18) = true := by decide +kernel
theorem t13_9_20 : pairs.all (test k U bs 13 9 20) = true := by decide +kernel
theorem t13_9_24 : pairs.all (test k U bs 13 9 24) = true := by decide +kernel
theorem block13_9 : pairs.all (fun b => pairs.all (test k U bs 13 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 9 b)) = true
  simp only [List.all_cons,List.all_nil,t13_9_3,t13_9_5,t13_9_6,t13_9_9,t13_9_10,t13_9_12,t13_9_17,t13_9_18,t13_9_20,t13_9_24,Bool.true_and]
theorem t13_10_3 : pairs.all (test k U bs 13 10 3) = true := by decide +kernel
theorem t13_10_5 : pairs.all (test k U bs 13 10 5) = true := by decide +kernel
theorem t13_10_6 : pairs.all (test k U bs 13 10 6) = true := by decide +kernel
theorem t13_10_9 : pairs.all (test k U bs 13 10 9) = true := by decide +kernel
theorem t13_10_10 : pairs.all (test k U bs 13 10 10) = true := by decide +kernel
theorem t13_10_12 : pairs.all (test k U bs 13 10 12) = true := by decide +kernel
theorem t13_10_17 : pairs.all (test k U bs 13 10 17) = true := by decide +kernel
theorem t13_10_18 : pairs.all (test k U bs 13 10 18) = true := by decide +kernel
theorem t13_10_20 : pairs.all (test k U bs 13 10 20) = true := by decide +kernel
theorem t13_10_24 : pairs.all (test k U bs 13 10 24) = true := by decide +kernel
theorem block13_10 : pairs.all (fun b => pairs.all (test k U bs 13 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 10 b)) = true
  simp only [List.all_cons,List.all_nil,t13_10_3,t13_10_5,t13_10_6,t13_10_9,t13_10_10,t13_10_12,t13_10_17,t13_10_18,t13_10_20,t13_10_24,Bool.true_and]
theorem t13_12_3 : pairs.all (test k U bs 13 12 3) = true := by decide +kernel
theorem t13_12_5 : pairs.all (test k U bs 13 12 5) = true := by decide +kernel
theorem t13_12_6 : pairs.all (test k U bs 13 12 6) = true := by decide +kernel
theorem t13_12_9 : pairs.all (test k U bs 13 12 9) = true := by decide +kernel
theorem t13_12_10 : pairs.all (test k U bs 13 12 10) = true := by decide +kernel
theorem t13_12_12 : pairs.all (test k U bs 13 12 12) = true := by decide +kernel
theorem t13_12_17 : pairs.all (test k U bs 13 12 17) = true := by decide +kernel
theorem t13_12_18 : pairs.all (test k U bs 13 12 18) = true := by decide +kernel
theorem t13_12_20 : pairs.all (test k U bs 13 12 20) = true := by decide +kernel
theorem t13_12_24 : pairs.all (test k U bs 13 12 24) = true := by decide +kernel
theorem block13_12 : pairs.all (fun b => pairs.all (test k U bs 13 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 12 b)) = true
  simp only [List.all_cons,List.all_nil,t13_12_3,t13_12_5,t13_12_6,t13_12_9,t13_12_10,t13_12_12,t13_12_17,t13_12_18,t13_12_20,t13_12_24,Bool.true_and]
theorem t13_17_3 : pairs.all (test k U bs 13 17 3) = true := by decide +kernel
theorem t13_17_5 : pairs.all (test k U bs 13 17 5) = true := by decide +kernel
theorem t13_17_6 : pairs.all (test k U bs 13 17 6) = true := by decide +kernel
theorem t13_17_9 : pairs.all (test k U bs 13 17 9) = true := by decide +kernel
theorem t13_17_10 : pairs.all (test k U bs 13 17 10) = true := by decide +kernel
theorem t13_17_12 : pairs.all (test k U bs 13 17 12) = true := by decide +kernel
theorem t13_17_17 : pairs.all (test k U bs 13 17 17) = true := by decide +kernel
theorem t13_17_18 : pairs.all (test k U bs 13 17 18) = true := by decide +kernel
theorem t13_17_20 : pairs.all (test k U bs 13 17 20) = true := by decide +kernel
theorem t13_17_24 : pairs.all (test k U bs 13 17 24) = true := by decide +kernel
theorem block13_17 : pairs.all (fun b => pairs.all (test k U bs 13 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 17 b)) = true
  simp only [List.all_cons,List.all_nil,t13_17_3,t13_17_5,t13_17_6,t13_17_9,t13_17_10,t13_17_12,t13_17_17,t13_17_18,t13_17_20,t13_17_24,Bool.true_and]
theorem t13_18_3 : pairs.all (test k U bs 13 18 3) = true := by decide +kernel
theorem t13_18_5 : pairs.all (test k U bs 13 18 5) = true := by decide +kernel
theorem t13_18_6 : pairs.all (test k U bs 13 18 6) = true := by decide +kernel
theorem t13_18_9 : pairs.all (test k U bs 13 18 9) = true := by decide +kernel
theorem t13_18_10 : pairs.all (test k U bs 13 18 10) = true := by decide +kernel
theorem t13_18_12 : pairs.all (test k U bs 13 18 12) = true := by decide +kernel
theorem t13_18_17 : pairs.all (test k U bs 13 18 17) = true := by decide +kernel
theorem t13_18_18 : pairs.all (test k U bs 13 18 18) = true := by decide +kernel
theorem t13_18_20 : pairs.all (test k U bs 13 18 20) = true := by decide +kernel
theorem t13_18_24 : pairs.all (test k U bs 13 18 24) = true := by decide +kernel
theorem block13_18 : pairs.all (fun b => pairs.all (test k U bs 13 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 18 b)) = true
  simp only [List.all_cons,List.all_nil,t13_18_3,t13_18_5,t13_18_6,t13_18_9,t13_18_10,t13_18_12,t13_18_17,t13_18_18,t13_18_20,t13_18_24,Bool.true_and]
theorem t13_20_3 : pairs.all (test k U bs 13 20 3) = true := by decide +kernel
theorem t13_20_5 : pairs.all (test k U bs 13 20 5) = true := by decide +kernel
theorem t13_20_6 : pairs.all (test k U bs 13 20 6) = true := by decide +kernel
theorem t13_20_9 : pairs.all (test k U bs 13 20 9) = true := by decide +kernel
theorem t13_20_10 : pairs.all (test k U bs 13 20 10) = true := by decide +kernel
theorem t13_20_12 : pairs.all (test k U bs 13 20 12) = true := by decide +kernel
theorem t13_20_17 : pairs.all (test k U bs 13 20 17) = true := by decide +kernel
theorem t13_20_18 : pairs.all (test k U bs 13 20 18) = true := by decide +kernel
theorem t13_20_20 : pairs.all (test k U bs 13 20 20) = true := by decide +kernel
theorem t13_20_24 : pairs.all (test k U bs 13 20 24) = true := by decide +kernel
theorem block13_20 : pairs.all (fun b => pairs.all (test k U bs 13 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 20 b)) = true
  simp only [List.all_cons,List.all_nil,t13_20_3,t13_20_5,t13_20_6,t13_20_9,t13_20_10,t13_20_12,t13_20_17,t13_20_18,t13_20_20,t13_20_24,Bool.true_and]
theorem t13_24_3 : pairs.all (test k U bs 13 24 3) = true := by decide +kernel
theorem t13_24_5 : pairs.all (test k U bs 13 24 5) = true := by decide +kernel
theorem t13_24_6 : pairs.all (test k U bs 13 24 6) = true := by decide +kernel
theorem t13_24_9 : pairs.all (test k U bs 13 24 9) = true := by decide +kernel
theorem t13_24_10 : pairs.all (test k U bs 13 24 10) = true := by decide +kernel
theorem t13_24_12 : pairs.all (test k U bs 13 24 12) = true := by decide +kernel
theorem t13_24_17 : pairs.all (test k U bs 13 24 17) = true := by decide +kernel
theorem t13_24_18 : pairs.all (test k U bs 13 24 18) = true := by decide +kernel
theorem t13_24_20 : pairs.all (test k U bs 13 24 20) = true := by decide +kernel
theorem t13_24_24 : pairs.all (test k U bs 13 24 24) = true := by decide +kernel
theorem block13_24 : pairs.all (fun b => pairs.all (test k U bs 13 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 13 24 b)) = true
  simp only [List.all_cons,List.all_nil,t13_24_3,t13_24_5,t13_24_6,t13_24_9,t13_24_10,t13_24_12,t13_24_17,t13_24_18,t13_24_20,t13_24_24,Bool.true_and]
theorem slab13 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 13 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 13 a b)) = true
  simp only [List.all_cons,List.all_nil,block13_3,block13_5,block13_6,block13_9,block13_10,block13_12,block13_17,block13_18,block13_20,block13_24,Bool.true_and]
theorem t14_3_3 : pairs.all (test k U bs 14 3 3) = true := by decide +kernel
theorem t14_3_5 : pairs.all (test k U bs 14 3 5) = true := by decide +kernel
theorem t14_3_6 : pairs.all (test k U bs 14 3 6) = true := by decide +kernel
theorem t14_3_9 : pairs.all (test k U bs 14 3 9) = true := by decide +kernel
theorem t14_3_10 : pairs.all (test k U bs 14 3 10) = true := by decide +kernel
theorem t14_3_12 : pairs.all (test k U bs 14 3 12) = true := by decide +kernel
theorem t14_3_17 : pairs.all (test k U bs 14 3 17) = true := by decide +kernel
theorem t14_3_18 : pairs.all (test k U bs 14 3 18) = true := by decide +kernel
theorem t14_3_20 : pairs.all (test k U bs 14 3 20) = true := by decide +kernel
theorem t14_3_24 : pairs.all (test k U bs 14 3 24) = true := by decide +kernel
theorem block14_3 : pairs.all (fun b => pairs.all (test k U bs 14 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 3 b)) = true
  simp only [List.all_cons,List.all_nil,t14_3_3,t14_3_5,t14_3_6,t14_3_9,t14_3_10,t14_3_12,t14_3_17,t14_3_18,t14_3_20,t14_3_24,Bool.true_and]
theorem t14_5_3 : pairs.all (test k U bs 14 5 3) = true := by decide +kernel
theorem t14_5_5 : pairs.all (test k U bs 14 5 5) = true := by decide +kernel
theorem t14_5_6 : pairs.all (test k U bs 14 5 6) = true := by decide +kernel
theorem t14_5_9 : pairs.all (test k U bs 14 5 9) = true := by decide +kernel
theorem t14_5_10 : pairs.all (test k U bs 14 5 10) = true := by decide +kernel
theorem t14_5_12 : pairs.all (test k U bs 14 5 12) = true := by decide +kernel
theorem t14_5_17 : pairs.all (test k U bs 14 5 17) = true := by decide +kernel
theorem t14_5_18 : pairs.all (test k U bs 14 5 18) = true := by decide +kernel
theorem t14_5_20 : pairs.all (test k U bs 14 5 20) = true := by decide +kernel
theorem t14_5_24 : pairs.all (test k U bs 14 5 24) = true := by decide +kernel
theorem block14_5 : pairs.all (fun b => pairs.all (test k U bs 14 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 5 b)) = true
  simp only [List.all_cons,List.all_nil,t14_5_3,t14_5_5,t14_5_6,t14_5_9,t14_5_10,t14_5_12,t14_5_17,t14_5_18,t14_5_20,t14_5_24,Bool.true_and]
theorem t14_6_3 : pairs.all (test k U bs 14 6 3) = true := by decide +kernel
theorem t14_6_5 : pairs.all (test k U bs 14 6 5) = true := by decide +kernel
theorem t14_6_6 : pairs.all (test k U bs 14 6 6) = true := by decide +kernel
theorem t14_6_9 : pairs.all (test k U bs 14 6 9) = true := by decide +kernel
theorem t14_6_10 : pairs.all (test k U bs 14 6 10) = true := by decide +kernel
theorem t14_6_12 : pairs.all (test k U bs 14 6 12) = true := by decide +kernel
theorem t14_6_17 : pairs.all (test k U bs 14 6 17) = true := by decide +kernel
theorem t14_6_18 : pairs.all (test k U bs 14 6 18) = true := by decide +kernel
theorem t14_6_20 : pairs.all (test k U bs 14 6 20) = true := by decide +kernel
theorem t14_6_24 : pairs.all (test k U bs 14 6 24) = true := by decide +kernel
theorem block14_6 : pairs.all (fun b => pairs.all (test k U bs 14 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 6 b)) = true
  simp only [List.all_cons,List.all_nil,t14_6_3,t14_6_5,t14_6_6,t14_6_9,t14_6_10,t14_6_12,t14_6_17,t14_6_18,t14_6_20,t14_6_24,Bool.true_and]
theorem t14_9_3 : pairs.all (test k U bs 14 9 3) = true := by decide +kernel
theorem t14_9_5 : pairs.all (test k U bs 14 9 5) = true := by decide +kernel
theorem t14_9_6 : pairs.all (test k U bs 14 9 6) = true := by decide +kernel
theorem t14_9_9 : pairs.all (test k U bs 14 9 9) = true := by decide +kernel
theorem t14_9_10 : pairs.all (test k U bs 14 9 10) = true := by decide +kernel
theorem t14_9_12 : pairs.all (test k U bs 14 9 12) = true := by decide +kernel
theorem t14_9_17 : pairs.all (test k U bs 14 9 17) = true := by decide +kernel
theorem t14_9_18 : pairs.all (test k U bs 14 9 18) = true := by decide +kernel
theorem t14_9_20 : pairs.all (test k U bs 14 9 20) = true := by decide +kernel
theorem t14_9_24 : pairs.all (test k U bs 14 9 24) = true := by decide +kernel
theorem block14_9 : pairs.all (fun b => pairs.all (test k U bs 14 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 9 b)) = true
  simp only [List.all_cons,List.all_nil,t14_9_3,t14_9_5,t14_9_6,t14_9_9,t14_9_10,t14_9_12,t14_9_17,t14_9_18,t14_9_20,t14_9_24,Bool.true_and]
theorem t14_10_3 : pairs.all (test k U bs 14 10 3) = true := by decide +kernel
theorem t14_10_5 : pairs.all (test k U bs 14 10 5) = true := by decide +kernel
theorem t14_10_6 : pairs.all (test k U bs 14 10 6) = true := by decide +kernel
theorem t14_10_9 : pairs.all (test k U bs 14 10 9) = true := by decide +kernel
theorem t14_10_10 : pairs.all (test k U bs 14 10 10) = true := by decide +kernel
theorem t14_10_12 : pairs.all (test k U bs 14 10 12) = true := by decide +kernel
theorem t14_10_17 : pairs.all (test k U bs 14 10 17) = true := by decide +kernel
theorem t14_10_18 : pairs.all (test k U bs 14 10 18) = true := by decide +kernel
theorem t14_10_20 : pairs.all (test k U bs 14 10 20) = true := by decide +kernel
theorem t14_10_24 : pairs.all (test k U bs 14 10 24) = true := by decide +kernel
theorem block14_10 : pairs.all (fun b => pairs.all (test k U bs 14 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 10 b)) = true
  simp only [List.all_cons,List.all_nil,t14_10_3,t14_10_5,t14_10_6,t14_10_9,t14_10_10,t14_10_12,t14_10_17,t14_10_18,t14_10_20,t14_10_24,Bool.true_and]
theorem t14_12_3 : pairs.all (test k U bs 14 12 3) = true := by decide +kernel
theorem t14_12_5 : pairs.all (test k U bs 14 12 5) = true := by decide +kernel
theorem t14_12_6 : pairs.all (test k U bs 14 12 6) = true := by decide +kernel
theorem t14_12_9 : pairs.all (test k U bs 14 12 9) = true := by decide +kernel
theorem t14_12_10 : pairs.all (test k U bs 14 12 10) = true := by decide +kernel
theorem t14_12_12 : pairs.all (test k U bs 14 12 12) = true := by decide +kernel
theorem t14_12_17 : pairs.all (test k U bs 14 12 17) = true := by decide +kernel
theorem t14_12_18 : pairs.all (test k U bs 14 12 18) = true := by decide +kernel
theorem t14_12_20 : pairs.all (test k U bs 14 12 20) = true := by decide +kernel
theorem t14_12_24 : pairs.all (test k U bs 14 12 24) = true := by decide +kernel
theorem block14_12 : pairs.all (fun b => pairs.all (test k U bs 14 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 12 b)) = true
  simp only [List.all_cons,List.all_nil,t14_12_3,t14_12_5,t14_12_6,t14_12_9,t14_12_10,t14_12_12,t14_12_17,t14_12_18,t14_12_20,t14_12_24,Bool.true_and]
theorem t14_17_3 : pairs.all (test k U bs 14 17 3) = true := by decide +kernel
theorem t14_17_5 : pairs.all (test k U bs 14 17 5) = true := by decide +kernel
theorem t14_17_6 : pairs.all (test k U bs 14 17 6) = true := by decide +kernel
theorem t14_17_9 : pairs.all (test k U bs 14 17 9) = true := by decide +kernel
theorem t14_17_10 : pairs.all (test k U bs 14 17 10) = true := by decide +kernel
theorem t14_17_12 : pairs.all (test k U bs 14 17 12) = true := by decide +kernel
theorem t14_17_17 : pairs.all (test k U bs 14 17 17) = true := by decide +kernel
theorem t14_17_18 : pairs.all (test k U bs 14 17 18) = true := by decide +kernel
theorem t14_17_20 : pairs.all (test k U bs 14 17 20) = true := by decide +kernel
theorem t14_17_24 : pairs.all (test k U bs 14 17 24) = true := by decide +kernel
theorem block14_17 : pairs.all (fun b => pairs.all (test k U bs 14 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 17 b)) = true
  simp only [List.all_cons,List.all_nil,t14_17_3,t14_17_5,t14_17_6,t14_17_9,t14_17_10,t14_17_12,t14_17_17,t14_17_18,t14_17_20,t14_17_24,Bool.true_and]
theorem t14_18_3 : pairs.all (test k U bs 14 18 3) = true := by decide +kernel
theorem t14_18_5 : pairs.all (test k U bs 14 18 5) = true := by decide +kernel
theorem t14_18_6 : pairs.all (test k U bs 14 18 6) = true := by decide +kernel
theorem t14_18_9 : pairs.all (test k U bs 14 18 9) = true := by decide +kernel
theorem t14_18_10 : pairs.all (test k U bs 14 18 10) = true := by decide +kernel
theorem t14_18_12 : pairs.all (test k U bs 14 18 12) = true := by decide +kernel
theorem t14_18_17 : pairs.all (test k U bs 14 18 17) = true := by decide +kernel
theorem t14_18_18 : pairs.all (test k U bs 14 18 18) = true := by decide +kernel
theorem t14_18_20 : pairs.all (test k U bs 14 18 20) = true := by decide +kernel
theorem t14_18_24 : pairs.all (test k U bs 14 18 24) = true := by decide +kernel
theorem block14_18 : pairs.all (fun b => pairs.all (test k U bs 14 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 18 b)) = true
  simp only [List.all_cons,List.all_nil,t14_18_3,t14_18_5,t14_18_6,t14_18_9,t14_18_10,t14_18_12,t14_18_17,t14_18_18,t14_18_20,t14_18_24,Bool.true_and]
theorem t14_20_3 : pairs.all (test k U bs 14 20 3) = true := by decide +kernel
theorem t14_20_5 : pairs.all (test k U bs 14 20 5) = true := by decide +kernel
theorem t14_20_6 : pairs.all (test k U bs 14 20 6) = true := by decide +kernel
theorem t14_20_9 : pairs.all (test k U bs 14 20 9) = true := by decide +kernel
theorem t14_20_10 : pairs.all (test k U bs 14 20 10) = true := by decide +kernel
theorem t14_20_12 : pairs.all (test k U bs 14 20 12) = true := by decide +kernel
theorem t14_20_17 : pairs.all (test k U bs 14 20 17) = true := by decide +kernel
theorem t14_20_18 : pairs.all (test k U bs 14 20 18) = true := by decide +kernel
theorem t14_20_20 : pairs.all (test k U bs 14 20 20) = true := by decide +kernel
theorem t14_20_24 : pairs.all (test k U bs 14 20 24) = true := by decide +kernel
theorem block14_20 : pairs.all (fun b => pairs.all (test k U bs 14 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 20 b)) = true
  simp only [List.all_cons,List.all_nil,t14_20_3,t14_20_5,t14_20_6,t14_20_9,t14_20_10,t14_20_12,t14_20_17,t14_20_18,t14_20_20,t14_20_24,Bool.true_and]
theorem t14_24_3 : pairs.all (test k U bs 14 24 3) = true := by decide +kernel
theorem t14_24_5 : pairs.all (test k U bs 14 24 5) = true := by decide +kernel
theorem t14_24_6 : pairs.all (test k U bs 14 24 6) = true := by decide +kernel
theorem t14_24_9 : pairs.all (test k U bs 14 24 9) = true := by decide +kernel
theorem t14_24_10 : pairs.all (test k U bs 14 24 10) = true := by decide +kernel
theorem t14_24_12 : pairs.all (test k U bs 14 24 12) = true := by decide +kernel
theorem t14_24_17 : pairs.all (test k U bs 14 24 17) = true := by decide +kernel
theorem t14_24_18 : pairs.all (test k U bs 14 24 18) = true := by decide +kernel
theorem t14_24_20 : pairs.all (test k U bs 14 24 20) = true := by decide +kernel
theorem t14_24_24 : pairs.all (test k U bs 14 24 24) = true := by decide +kernel
theorem block14_24 : pairs.all (fun b => pairs.all (test k U bs 14 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 14 24 b)) = true
  simp only [List.all_cons,List.all_nil,t14_24_3,t14_24_5,t14_24_6,t14_24_9,t14_24_10,t14_24_12,t14_24_17,t14_24_18,t14_24_20,t14_24_24,Bool.true_and]
theorem slab14 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 14 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 14 a b)) = true
  simp only [List.all_cons,List.all_nil,block14_3,block14_5,block14_6,block14_9,block14_10,block14_12,block14_17,block14_18,block14_20,block14_24,Bool.true_and]
theorem t19_3_3 : pairs.all (test k U bs 19 3 3) = true := by decide +kernel
theorem t19_3_5 : pairs.all (test k U bs 19 3 5) = true := by decide +kernel
theorem t19_3_6 : pairs.all (test k U bs 19 3 6) = true := by decide +kernel
theorem t19_3_9 : pairs.all (test k U bs 19 3 9) = true := by decide +kernel
theorem t19_3_10 : pairs.all (test k U bs 19 3 10) = true := by decide +kernel
theorem t19_3_12 : pairs.all (test k U bs 19 3 12) = true := by decide +kernel
theorem t19_3_17 : pairs.all (test k U bs 19 3 17) = true := by decide +kernel
theorem t19_3_18 : pairs.all (test k U bs 19 3 18) = true := by decide +kernel
theorem t19_3_20 : pairs.all (test k U bs 19 3 20) = true := by decide +kernel
theorem t19_3_24 : pairs.all (test k U bs 19 3 24) = true := by decide +kernel
theorem block19_3 : pairs.all (fun b => pairs.all (test k U bs 19 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 3 b)) = true
  simp only [List.all_cons,List.all_nil,t19_3_3,t19_3_5,t19_3_6,t19_3_9,t19_3_10,t19_3_12,t19_3_17,t19_3_18,t19_3_20,t19_3_24,Bool.true_and]
theorem t19_5_3 : pairs.all (test k U bs 19 5 3) = true := by decide +kernel
theorem t19_5_5 : pairs.all (test k U bs 19 5 5) = true := by decide +kernel
theorem t19_5_6 : pairs.all (test k U bs 19 5 6) = true := by decide +kernel
theorem t19_5_9 : pairs.all (test k U bs 19 5 9) = true := by decide +kernel
theorem t19_5_10 : pairs.all (test k U bs 19 5 10) = true := by decide +kernel
theorem t19_5_12 : pairs.all (test k U bs 19 5 12) = true := by decide +kernel
theorem t19_5_17 : pairs.all (test k U bs 19 5 17) = true := by decide +kernel
theorem t19_5_18 : pairs.all (test k U bs 19 5 18) = true := by decide +kernel
theorem t19_5_20 : pairs.all (test k U bs 19 5 20) = true := by decide +kernel
theorem t19_5_24 : pairs.all (test k U bs 19 5 24) = true := by decide +kernel
theorem block19_5 : pairs.all (fun b => pairs.all (test k U bs 19 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 5 b)) = true
  simp only [List.all_cons,List.all_nil,t19_5_3,t19_5_5,t19_5_6,t19_5_9,t19_5_10,t19_5_12,t19_5_17,t19_5_18,t19_5_20,t19_5_24,Bool.true_and]
theorem t19_6_3 : pairs.all (test k U bs 19 6 3) = true := by decide +kernel
theorem t19_6_5 : pairs.all (test k U bs 19 6 5) = true := by decide +kernel
theorem t19_6_6 : pairs.all (test k U bs 19 6 6) = true := by decide +kernel
theorem t19_6_9 : pairs.all (test k U bs 19 6 9) = true := by decide +kernel
theorem t19_6_10 : pairs.all (test k U bs 19 6 10) = true := by decide +kernel
theorem t19_6_12 : pairs.all (test k U bs 19 6 12) = true := by decide +kernel
theorem t19_6_17 : pairs.all (test k U bs 19 6 17) = true := by decide +kernel
theorem t19_6_18 : pairs.all (test k U bs 19 6 18) = true := by decide +kernel
theorem t19_6_20 : pairs.all (test k U bs 19 6 20) = true := by decide +kernel
theorem t19_6_24 : pairs.all (test k U bs 19 6 24) = true := by decide +kernel
theorem block19_6 : pairs.all (fun b => pairs.all (test k U bs 19 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 6 b)) = true
  simp only [List.all_cons,List.all_nil,t19_6_3,t19_6_5,t19_6_6,t19_6_9,t19_6_10,t19_6_12,t19_6_17,t19_6_18,t19_6_20,t19_6_24,Bool.true_and]
theorem t19_9_3 : pairs.all (test k U bs 19 9 3) = true := by decide +kernel
theorem t19_9_5 : pairs.all (test k U bs 19 9 5) = true := by decide +kernel
theorem t19_9_6 : pairs.all (test k U bs 19 9 6) = true := by decide +kernel
theorem t19_9_9 : pairs.all (test k U bs 19 9 9) = true := by decide +kernel
theorem t19_9_10 : pairs.all (test k U bs 19 9 10) = true := by decide +kernel
theorem t19_9_12 : pairs.all (test k U bs 19 9 12) = true := by decide +kernel
theorem t19_9_17 : pairs.all (test k U bs 19 9 17) = true := by decide +kernel
theorem t19_9_18 : pairs.all (test k U bs 19 9 18) = true := by decide +kernel
theorem t19_9_20 : pairs.all (test k U bs 19 9 20) = true := by decide +kernel
theorem t19_9_24 : pairs.all (test k U bs 19 9 24) = true := by decide +kernel
theorem block19_9 : pairs.all (fun b => pairs.all (test k U bs 19 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 9 b)) = true
  simp only [List.all_cons,List.all_nil,t19_9_3,t19_9_5,t19_9_6,t19_9_9,t19_9_10,t19_9_12,t19_9_17,t19_9_18,t19_9_20,t19_9_24,Bool.true_and]
theorem t19_10_3 : pairs.all (test k U bs 19 10 3) = true := by decide +kernel
theorem t19_10_5 : pairs.all (test k U bs 19 10 5) = true := by decide +kernel
theorem t19_10_6 : pairs.all (test k U bs 19 10 6) = true := by decide +kernel
theorem t19_10_9 : pairs.all (test k U bs 19 10 9) = true := by decide +kernel
theorem t19_10_10 : pairs.all (test k U bs 19 10 10) = true := by decide +kernel
theorem t19_10_12 : pairs.all (test k U bs 19 10 12) = true := by decide +kernel
theorem t19_10_17 : pairs.all (test k U bs 19 10 17) = true := by decide +kernel
theorem t19_10_18 : pairs.all (test k U bs 19 10 18) = true := by decide +kernel
theorem t19_10_20 : pairs.all (test k U bs 19 10 20) = true := by decide +kernel
theorem t19_10_24 : pairs.all (test k U bs 19 10 24) = true := by decide +kernel
theorem block19_10 : pairs.all (fun b => pairs.all (test k U bs 19 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 10 b)) = true
  simp only [List.all_cons,List.all_nil,t19_10_3,t19_10_5,t19_10_6,t19_10_9,t19_10_10,t19_10_12,t19_10_17,t19_10_18,t19_10_20,t19_10_24,Bool.true_and]
theorem t19_12_3 : pairs.all (test k U bs 19 12 3) = true := by decide +kernel
theorem t19_12_5 : pairs.all (test k U bs 19 12 5) = true := by decide +kernel
theorem t19_12_6 : pairs.all (test k U bs 19 12 6) = true := by decide +kernel
theorem t19_12_9 : pairs.all (test k U bs 19 12 9) = true := by decide +kernel
theorem t19_12_10 : pairs.all (test k U bs 19 12 10) = true := by decide +kernel
theorem t19_12_12 : pairs.all (test k U bs 19 12 12) = true := by decide +kernel
theorem t19_12_17 : pairs.all (test k U bs 19 12 17) = true := by decide +kernel
theorem t19_12_18 : pairs.all (test k U bs 19 12 18) = true := by decide +kernel
theorem t19_12_20 : pairs.all (test k U bs 19 12 20) = true := by decide +kernel
theorem t19_12_24 : pairs.all (test k U bs 19 12 24) = true := by decide +kernel
theorem block19_12 : pairs.all (fun b => pairs.all (test k U bs 19 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 12 b)) = true
  simp only [List.all_cons,List.all_nil,t19_12_3,t19_12_5,t19_12_6,t19_12_9,t19_12_10,t19_12_12,t19_12_17,t19_12_18,t19_12_20,t19_12_24,Bool.true_and]
theorem t19_17_3 : pairs.all (test k U bs 19 17 3) = true := by decide +kernel
theorem t19_17_5 : pairs.all (test k U bs 19 17 5) = true := by decide +kernel
theorem t19_17_6 : pairs.all (test k U bs 19 17 6) = true := by decide +kernel
theorem t19_17_9 : pairs.all (test k U bs 19 17 9) = true := by decide +kernel
theorem t19_17_10 : pairs.all (test k U bs 19 17 10) = true := by decide +kernel
theorem t19_17_12 : pairs.all (test k U bs 19 17 12) = true := by decide +kernel
theorem t19_17_17 : pairs.all (test k U bs 19 17 17) = true := by decide +kernel
theorem t19_17_18 : pairs.all (test k U bs 19 17 18) = true := by decide +kernel
theorem t19_17_20 : pairs.all (test k U bs 19 17 20) = true := by decide +kernel
theorem t19_17_24 : pairs.all (test k U bs 19 17 24) = true := by decide +kernel
theorem block19_17 : pairs.all (fun b => pairs.all (test k U bs 19 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 17 b)) = true
  simp only [List.all_cons,List.all_nil,t19_17_3,t19_17_5,t19_17_6,t19_17_9,t19_17_10,t19_17_12,t19_17_17,t19_17_18,t19_17_20,t19_17_24,Bool.true_and]
theorem t19_18_3 : pairs.all (test k U bs 19 18 3) = true := by decide +kernel
theorem t19_18_5 : pairs.all (test k U bs 19 18 5) = true := by decide +kernel
theorem t19_18_6 : pairs.all (test k U bs 19 18 6) = true := by decide +kernel
theorem t19_18_9 : pairs.all (test k U bs 19 18 9) = true := by decide +kernel
theorem t19_18_10 : pairs.all (test k U bs 19 18 10) = true := by decide +kernel
theorem t19_18_12 : pairs.all (test k U bs 19 18 12) = true := by decide +kernel
theorem t19_18_17 : pairs.all (test k U bs 19 18 17) = true := by decide +kernel
theorem t19_18_18 : pairs.all (test k U bs 19 18 18) = true := by decide +kernel
theorem t19_18_20 : pairs.all (test k U bs 19 18 20) = true := by decide +kernel
theorem t19_18_24 : pairs.all (test k U bs 19 18 24) = true := by decide +kernel
theorem block19_18 : pairs.all (fun b => pairs.all (test k U bs 19 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 18 b)) = true
  simp only [List.all_cons,List.all_nil,t19_18_3,t19_18_5,t19_18_6,t19_18_9,t19_18_10,t19_18_12,t19_18_17,t19_18_18,t19_18_20,t19_18_24,Bool.true_and]
theorem t19_20_3 : pairs.all (test k U bs 19 20 3) = true := by decide +kernel
theorem t19_20_5 : pairs.all (test k U bs 19 20 5) = true := by decide +kernel
theorem t19_20_6 : pairs.all (test k U bs 19 20 6) = true := by decide +kernel
theorem t19_20_9 : pairs.all (test k U bs 19 20 9) = true := by decide +kernel
theorem t19_20_10 : pairs.all (test k U bs 19 20 10) = true := by decide +kernel
theorem t19_20_12 : pairs.all (test k U bs 19 20 12) = true := by decide +kernel
theorem t19_20_17 : pairs.all (test k U bs 19 20 17) = true := by decide +kernel
theorem t19_20_18 : pairs.all (test k U bs 19 20 18) = true := by decide +kernel
theorem t19_20_20 : pairs.all (test k U bs 19 20 20) = true := by decide +kernel
theorem t19_20_24 : pairs.all (test k U bs 19 20 24) = true := by decide +kernel
theorem block19_20 : pairs.all (fun b => pairs.all (test k U bs 19 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 20 b)) = true
  simp only [List.all_cons,List.all_nil,t19_20_3,t19_20_5,t19_20_6,t19_20_9,t19_20_10,t19_20_12,t19_20_17,t19_20_18,t19_20_20,t19_20_24,Bool.true_and]
theorem t19_24_3 : pairs.all (test k U bs 19 24 3) = true := by decide +kernel
theorem t19_24_5 : pairs.all (test k U bs 19 24 5) = true := by decide +kernel
theorem t19_24_6 : pairs.all (test k U bs 19 24 6) = true := by decide +kernel
theorem t19_24_9 : pairs.all (test k U bs 19 24 9) = true := by decide +kernel
theorem t19_24_10 : pairs.all (test k U bs 19 24 10) = true := by decide +kernel
theorem t19_24_12 : pairs.all (test k U bs 19 24 12) = true := by decide +kernel
theorem t19_24_17 : pairs.all (test k U bs 19 24 17) = true := by decide +kernel
theorem t19_24_18 : pairs.all (test k U bs 19 24 18) = true := by decide +kernel
theorem t19_24_20 : pairs.all (test k U bs 19 24 20) = true := by decide +kernel
theorem t19_24_24 : pairs.all (test k U bs 19 24 24) = true := by decide +kernel
theorem block19_24 : pairs.all (fun b => pairs.all (test k U bs 19 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 19 24 b)) = true
  simp only [List.all_cons,List.all_nil,t19_24_3,t19_24_5,t19_24_6,t19_24_9,t19_24_10,t19_24_12,t19_24_17,t19_24_18,t19_24_20,t19_24_24,Bool.true_and]
theorem slab19 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 19 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 19 a b)) = true
  simp only [List.all_cons,List.all_nil,block19_3,block19_5,block19_6,block19_9,block19_10,block19_12,block19_17,block19_18,block19_20,block19_24,Bool.true_and]
theorem t21_3_3 : pairs.all (test k U bs 21 3 3) = true := by decide +kernel
theorem t21_3_5 : pairs.all (test k U bs 21 3 5) = true := by decide +kernel
theorem t21_3_6 : pairs.all (test k U bs 21 3 6) = true := by decide +kernel
theorem t21_3_9 : pairs.all (test k U bs 21 3 9) = true := by decide +kernel
theorem t21_3_10 : pairs.all (test k U bs 21 3 10) = true := by decide +kernel
theorem t21_3_12 : pairs.all (test k U bs 21 3 12) = true := by decide +kernel
theorem t21_3_17 : pairs.all (test k U bs 21 3 17) = true := by decide +kernel
theorem t21_3_18 : pairs.all (test k U bs 21 3 18) = true := by decide +kernel
theorem t21_3_20 : pairs.all (test k U bs 21 3 20) = true := by decide +kernel
theorem t21_3_24 : pairs.all (test k U bs 21 3 24) = true := by decide +kernel
theorem block21_3 : pairs.all (fun b => pairs.all (test k U bs 21 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 3 b)) = true
  simp only [List.all_cons,List.all_nil,t21_3_3,t21_3_5,t21_3_6,t21_3_9,t21_3_10,t21_3_12,t21_3_17,t21_3_18,t21_3_20,t21_3_24,Bool.true_and]
theorem t21_5_3 : pairs.all (test k U bs 21 5 3) = true := by decide +kernel
theorem t21_5_5 : pairs.all (test k U bs 21 5 5) = true := by decide +kernel
theorem t21_5_6 : pairs.all (test k U bs 21 5 6) = true := by decide +kernel
theorem t21_5_9 : pairs.all (test k U bs 21 5 9) = true := by decide +kernel
theorem t21_5_10 : pairs.all (test k U bs 21 5 10) = true := by decide +kernel
theorem t21_5_12 : pairs.all (test k U bs 21 5 12) = true := by decide +kernel
theorem t21_5_17 : pairs.all (test k U bs 21 5 17) = true := by decide +kernel
theorem t21_5_18 : pairs.all (test k U bs 21 5 18) = true := by decide +kernel
theorem t21_5_20 : pairs.all (test k U bs 21 5 20) = true := by decide +kernel
theorem t21_5_24 : pairs.all (test k U bs 21 5 24) = true := by decide +kernel
theorem block21_5 : pairs.all (fun b => pairs.all (test k U bs 21 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 5 b)) = true
  simp only [List.all_cons,List.all_nil,t21_5_3,t21_5_5,t21_5_6,t21_5_9,t21_5_10,t21_5_12,t21_5_17,t21_5_18,t21_5_20,t21_5_24,Bool.true_and]
theorem t21_6_3 : pairs.all (test k U bs 21 6 3) = true := by decide +kernel
theorem t21_6_5 : pairs.all (test k U bs 21 6 5) = true := by decide +kernel
theorem t21_6_6 : pairs.all (test k U bs 21 6 6) = true := by decide +kernel
theorem t21_6_9 : pairs.all (test k U bs 21 6 9) = true := by decide +kernel
theorem t21_6_10 : pairs.all (test k U bs 21 6 10) = true := by decide +kernel
theorem t21_6_12 : pairs.all (test k U bs 21 6 12) = true := by decide +kernel
theorem t21_6_17 : pairs.all (test k U bs 21 6 17) = true := by decide +kernel
theorem t21_6_18 : pairs.all (test k U bs 21 6 18) = true := by decide +kernel
theorem t21_6_20 : pairs.all (test k U bs 21 6 20) = true := by decide +kernel
theorem t21_6_24 : pairs.all (test k U bs 21 6 24) = true := by decide +kernel
theorem block21_6 : pairs.all (fun b => pairs.all (test k U bs 21 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 6 b)) = true
  simp only [List.all_cons,List.all_nil,t21_6_3,t21_6_5,t21_6_6,t21_6_9,t21_6_10,t21_6_12,t21_6_17,t21_6_18,t21_6_20,t21_6_24,Bool.true_and]
theorem t21_9_3 : pairs.all (test k U bs 21 9 3) = true := by decide +kernel
theorem t21_9_5 : pairs.all (test k U bs 21 9 5) = true := by decide +kernel
theorem t21_9_6 : pairs.all (test k U bs 21 9 6) = true := by decide +kernel
theorem t21_9_9 : pairs.all (test k U bs 21 9 9) = true := by decide +kernel
theorem t21_9_10 : pairs.all (test k U bs 21 9 10) = true := by decide +kernel
theorem t21_9_12 : pairs.all (test k U bs 21 9 12) = true := by decide +kernel
theorem t21_9_17 : pairs.all (test k U bs 21 9 17) = true := by decide +kernel
theorem t21_9_18 : pairs.all (test k U bs 21 9 18) = true := by decide +kernel
theorem t21_9_20 : pairs.all (test k U bs 21 9 20) = true := by decide +kernel
theorem t21_9_24 : pairs.all (test k U bs 21 9 24) = true := by decide +kernel
theorem block21_9 : pairs.all (fun b => pairs.all (test k U bs 21 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 9 b)) = true
  simp only [List.all_cons,List.all_nil,t21_9_3,t21_9_5,t21_9_6,t21_9_9,t21_9_10,t21_9_12,t21_9_17,t21_9_18,t21_9_20,t21_9_24,Bool.true_and]
theorem t21_10_3 : pairs.all (test k U bs 21 10 3) = true := by decide +kernel
theorem t21_10_5 : pairs.all (test k U bs 21 10 5) = true := by decide +kernel
theorem t21_10_6 : pairs.all (test k U bs 21 10 6) = true := by decide +kernel
theorem t21_10_9 : pairs.all (test k U bs 21 10 9) = true := by decide +kernel
theorem t21_10_10 : pairs.all (test k U bs 21 10 10) = true := by decide +kernel
theorem t21_10_12 : pairs.all (test k U bs 21 10 12) = true := by decide +kernel
theorem t21_10_17 : pairs.all (test k U bs 21 10 17) = true := by decide +kernel
theorem t21_10_18 : pairs.all (test k U bs 21 10 18) = true := by decide +kernel
theorem t21_10_20 : pairs.all (test k U bs 21 10 20) = true := by decide +kernel
theorem t21_10_24 : pairs.all (test k U bs 21 10 24) = true := by decide +kernel
theorem block21_10 : pairs.all (fun b => pairs.all (test k U bs 21 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 10 b)) = true
  simp only [List.all_cons,List.all_nil,t21_10_3,t21_10_5,t21_10_6,t21_10_9,t21_10_10,t21_10_12,t21_10_17,t21_10_18,t21_10_20,t21_10_24,Bool.true_and]
theorem t21_12_3 : pairs.all (test k U bs 21 12 3) = true := by decide +kernel
theorem t21_12_5 : pairs.all (test k U bs 21 12 5) = true := by decide +kernel
theorem t21_12_6 : pairs.all (test k U bs 21 12 6) = true := by decide +kernel
theorem t21_12_9 : pairs.all (test k U bs 21 12 9) = true := by decide +kernel
theorem t21_12_10 : pairs.all (test k U bs 21 12 10) = true := by decide +kernel
theorem t21_12_12 : pairs.all (test k U bs 21 12 12) = true := by decide +kernel
theorem t21_12_17 : pairs.all (test k U bs 21 12 17) = true := by decide +kernel
theorem t21_12_18 : pairs.all (test k U bs 21 12 18) = true := by decide +kernel
theorem t21_12_20 : pairs.all (test k U bs 21 12 20) = true := by decide +kernel
theorem t21_12_24 : pairs.all (test k U bs 21 12 24) = true := by decide +kernel
theorem block21_12 : pairs.all (fun b => pairs.all (test k U bs 21 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 12 b)) = true
  simp only [List.all_cons,List.all_nil,t21_12_3,t21_12_5,t21_12_6,t21_12_9,t21_12_10,t21_12_12,t21_12_17,t21_12_18,t21_12_20,t21_12_24,Bool.true_and]
theorem t21_17_3 : pairs.all (test k U bs 21 17 3) = true := by decide +kernel
theorem t21_17_5 : pairs.all (test k U bs 21 17 5) = true := by decide +kernel
theorem t21_17_6 : pairs.all (test k U bs 21 17 6) = true := by decide +kernel
theorem t21_17_9 : pairs.all (test k U bs 21 17 9) = true := by decide +kernel
theorem t21_17_10 : pairs.all (test k U bs 21 17 10) = true := by decide +kernel
theorem t21_17_12 : pairs.all (test k U bs 21 17 12) = true := by decide +kernel
theorem t21_17_17 : pairs.all (test k U bs 21 17 17) = true := by decide +kernel
theorem t21_17_18 : pairs.all (test k U bs 21 17 18) = true := by decide +kernel
theorem t21_17_20 : pairs.all (test k U bs 21 17 20) = true := by decide +kernel
theorem t21_17_24 : pairs.all (test k U bs 21 17 24) = true := by decide +kernel
theorem block21_17 : pairs.all (fun b => pairs.all (test k U bs 21 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 17 b)) = true
  simp only [List.all_cons,List.all_nil,t21_17_3,t21_17_5,t21_17_6,t21_17_9,t21_17_10,t21_17_12,t21_17_17,t21_17_18,t21_17_20,t21_17_24,Bool.true_and]
theorem t21_18_3 : pairs.all (test k U bs 21 18 3) = true := by decide +kernel
theorem t21_18_5 : pairs.all (test k U bs 21 18 5) = true := by decide +kernel
theorem t21_18_6 : pairs.all (test k U bs 21 18 6) = true := by decide +kernel
theorem t21_18_9 : pairs.all (test k U bs 21 18 9) = true := by decide +kernel
theorem t21_18_10 : pairs.all (test k U bs 21 18 10) = true := by decide +kernel
theorem t21_18_12 : pairs.all (test k U bs 21 18 12) = true := by decide +kernel
theorem t21_18_17 : pairs.all (test k U bs 21 18 17) = true := by decide +kernel
theorem t21_18_18 : pairs.all (test k U bs 21 18 18) = true := by decide +kernel
theorem t21_18_20 : pairs.all (test k U bs 21 18 20) = true := by decide +kernel
theorem t21_18_24 : pairs.all (test k U bs 21 18 24) = true := by decide +kernel
theorem block21_18 : pairs.all (fun b => pairs.all (test k U bs 21 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 18 b)) = true
  simp only [List.all_cons,List.all_nil,t21_18_3,t21_18_5,t21_18_6,t21_18_9,t21_18_10,t21_18_12,t21_18_17,t21_18_18,t21_18_20,t21_18_24,Bool.true_and]
theorem t21_20_3 : pairs.all (test k U bs 21 20 3) = true := by decide +kernel
theorem t21_20_5 : pairs.all (test k U bs 21 20 5) = true := by decide +kernel
theorem t21_20_6 : pairs.all (test k U bs 21 20 6) = true := by decide +kernel
theorem t21_20_9 : pairs.all (test k U bs 21 20 9) = true := by decide +kernel
theorem t21_20_10 : pairs.all (test k U bs 21 20 10) = true := by decide +kernel
theorem t21_20_12 : pairs.all (test k U bs 21 20 12) = true := by decide +kernel
theorem t21_20_17 : pairs.all (test k U bs 21 20 17) = true := by decide +kernel
theorem t21_20_18 : pairs.all (test k U bs 21 20 18) = true := by decide +kernel
theorem t21_20_20 : pairs.all (test k U bs 21 20 20) = true := by decide +kernel
theorem t21_20_24 : pairs.all (test k U bs 21 20 24) = true := by decide +kernel
theorem block21_20 : pairs.all (fun b => pairs.all (test k U bs 21 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 20 b)) = true
  simp only [List.all_cons,List.all_nil,t21_20_3,t21_20_5,t21_20_6,t21_20_9,t21_20_10,t21_20_12,t21_20_17,t21_20_18,t21_20_20,t21_20_24,Bool.true_and]
theorem t21_24_3 : pairs.all (test k U bs 21 24 3) = true := by decide +kernel
theorem t21_24_5 : pairs.all (test k U bs 21 24 5) = true := by decide +kernel
theorem t21_24_6 : pairs.all (test k U bs 21 24 6) = true := by decide +kernel
theorem t21_24_9 : pairs.all (test k U bs 21 24 9) = true := by decide +kernel
theorem t21_24_10 : pairs.all (test k U bs 21 24 10) = true := by decide +kernel
theorem t21_24_12 : pairs.all (test k U bs 21 24 12) = true := by decide +kernel
theorem t21_24_17 : pairs.all (test k U bs 21 24 17) = true := by decide +kernel
theorem t21_24_18 : pairs.all (test k U bs 21 24 18) = true := by decide +kernel
theorem t21_24_20 : pairs.all (test k U bs 21 24 20) = true := by decide +kernel
theorem t21_24_24 : pairs.all (test k U bs 21 24 24) = true := by decide +kernel
theorem block21_24 : pairs.all (fun b => pairs.all (test k U bs 21 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 21 24 b)) = true
  simp only [List.all_cons,List.all_nil,t21_24_3,t21_24_5,t21_24_6,t21_24_9,t21_24_10,t21_24_12,t21_24_17,t21_24_18,t21_24_20,t21_24_24,Bool.true_and]
theorem slab21 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 21 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 21 a b)) = true
  simp only [List.all_cons,List.all_nil,block21_3,block21_5,block21_6,block21_9,block21_10,block21_12,block21_17,block21_18,block21_20,block21_24,Bool.true_and]
theorem t22_3_3 : pairs.all (test k U bs 22 3 3) = true := by decide +kernel
theorem t22_3_5 : pairs.all (test k U bs 22 3 5) = true := by decide +kernel
theorem t22_3_6 : pairs.all (test k U bs 22 3 6) = true := by decide +kernel
theorem t22_3_9 : pairs.all (test k U bs 22 3 9) = true := by decide +kernel
theorem t22_3_10 : pairs.all (test k U bs 22 3 10) = true := by decide +kernel
theorem t22_3_12 : pairs.all (test k U bs 22 3 12) = true := by decide +kernel
theorem t22_3_17 : pairs.all (test k U bs 22 3 17) = true := by decide +kernel
theorem t22_3_18 : pairs.all (test k U bs 22 3 18) = true := by decide +kernel
theorem t22_3_20 : pairs.all (test k U bs 22 3 20) = true := by decide +kernel
theorem t22_3_24 : pairs.all (test k U bs 22 3 24) = true := by decide +kernel
theorem block22_3 : pairs.all (fun b => pairs.all (test k U bs 22 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 3 b)) = true
  simp only [List.all_cons,List.all_nil,t22_3_3,t22_3_5,t22_3_6,t22_3_9,t22_3_10,t22_3_12,t22_3_17,t22_3_18,t22_3_20,t22_3_24,Bool.true_and]
theorem t22_5_3 : pairs.all (test k U bs 22 5 3) = true := by decide +kernel
theorem t22_5_5 : pairs.all (test k U bs 22 5 5) = true := by decide +kernel
theorem t22_5_6 : pairs.all (test k U bs 22 5 6) = true := by decide +kernel
theorem t22_5_9 : pairs.all (test k U bs 22 5 9) = true := by decide +kernel
theorem t22_5_10 : pairs.all (test k U bs 22 5 10) = true := by decide +kernel
theorem t22_5_12 : pairs.all (test k U bs 22 5 12) = true := by decide +kernel
theorem t22_5_17 : pairs.all (test k U bs 22 5 17) = true := by decide +kernel
theorem t22_5_18 : pairs.all (test k U bs 22 5 18) = true := by decide +kernel
theorem t22_5_20 : pairs.all (test k U bs 22 5 20) = true := by decide +kernel
theorem t22_5_24 : pairs.all (test k U bs 22 5 24) = true := by decide +kernel
theorem block22_5 : pairs.all (fun b => pairs.all (test k U bs 22 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 5 b)) = true
  simp only [List.all_cons,List.all_nil,t22_5_3,t22_5_5,t22_5_6,t22_5_9,t22_5_10,t22_5_12,t22_5_17,t22_5_18,t22_5_20,t22_5_24,Bool.true_and]
theorem t22_6_3 : pairs.all (test k U bs 22 6 3) = true := by decide +kernel
theorem t22_6_5 : pairs.all (test k U bs 22 6 5) = true := by decide +kernel
theorem t22_6_6 : pairs.all (test k U bs 22 6 6) = true := by decide +kernel
theorem t22_6_9 : pairs.all (test k U bs 22 6 9) = true := by decide +kernel
theorem t22_6_10 : pairs.all (test k U bs 22 6 10) = true := by decide +kernel
theorem t22_6_12 : pairs.all (test k U bs 22 6 12) = true := by decide +kernel
theorem t22_6_17 : pairs.all (test k U bs 22 6 17) = true := by decide +kernel
theorem t22_6_18 : pairs.all (test k U bs 22 6 18) = true := by decide +kernel
theorem t22_6_20 : pairs.all (test k U bs 22 6 20) = true := by decide +kernel
theorem t22_6_24 : pairs.all (test k U bs 22 6 24) = true := by decide +kernel
theorem block22_6 : pairs.all (fun b => pairs.all (test k U bs 22 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 6 b)) = true
  simp only [List.all_cons,List.all_nil,t22_6_3,t22_6_5,t22_6_6,t22_6_9,t22_6_10,t22_6_12,t22_6_17,t22_6_18,t22_6_20,t22_6_24,Bool.true_and]
theorem t22_9_3 : pairs.all (test k U bs 22 9 3) = true := by decide +kernel
theorem t22_9_5 : pairs.all (test k U bs 22 9 5) = true := by decide +kernel
theorem t22_9_6 : pairs.all (test k U bs 22 9 6) = true := by decide +kernel
theorem t22_9_9 : pairs.all (test k U bs 22 9 9) = true := by decide +kernel
theorem t22_9_10 : pairs.all (test k U bs 22 9 10) = true := by decide +kernel
theorem t22_9_12 : pairs.all (test k U bs 22 9 12) = true := by decide +kernel
theorem t22_9_17 : pairs.all (test k U bs 22 9 17) = true := by decide +kernel
theorem t22_9_18 : pairs.all (test k U bs 22 9 18) = true := by decide +kernel
theorem t22_9_20 : pairs.all (test k U bs 22 9 20) = true := by decide +kernel
theorem t22_9_24 : pairs.all (test k U bs 22 9 24) = true := by decide +kernel
theorem block22_9 : pairs.all (fun b => pairs.all (test k U bs 22 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 9 b)) = true
  simp only [List.all_cons,List.all_nil,t22_9_3,t22_9_5,t22_9_6,t22_9_9,t22_9_10,t22_9_12,t22_9_17,t22_9_18,t22_9_20,t22_9_24,Bool.true_and]
theorem t22_10_3 : pairs.all (test k U bs 22 10 3) = true := by decide +kernel
theorem t22_10_5 : pairs.all (test k U bs 22 10 5) = true := by decide +kernel
theorem t22_10_6 : pairs.all (test k U bs 22 10 6) = true := by decide +kernel
theorem t22_10_9 : pairs.all (test k U bs 22 10 9) = true := by decide +kernel
theorem t22_10_10 : pairs.all (test k U bs 22 10 10) = true := by decide +kernel
theorem t22_10_12 : pairs.all (test k U bs 22 10 12) = true := by decide +kernel
theorem t22_10_17 : pairs.all (test k U bs 22 10 17) = true := by decide +kernel
theorem t22_10_18 : pairs.all (test k U bs 22 10 18) = true := by decide +kernel
theorem t22_10_20 : pairs.all (test k U bs 22 10 20) = true := by decide +kernel
theorem t22_10_24 : pairs.all (test k U bs 22 10 24) = true := by decide +kernel
theorem block22_10 : pairs.all (fun b => pairs.all (test k U bs 22 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 10 b)) = true
  simp only [List.all_cons,List.all_nil,t22_10_3,t22_10_5,t22_10_6,t22_10_9,t22_10_10,t22_10_12,t22_10_17,t22_10_18,t22_10_20,t22_10_24,Bool.true_and]
theorem t22_12_3 : pairs.all (test k U bs 22 12 3) = true := by decide +kernel
theorem t22_12_5 : pairs.all (test k U bs 22 12 5) = true := by decide +kernel
theorem t22_12_6 : pairs.all (test k U bs 22 12 6) = true := by decide +kernel
theorem t22_12_9 : pairs.all (test k U bs 22 12 9) = true := by decide +kernel
theorem t22_12_10 : pairs.all (test k U bs 22 12 10) = true := by decide +kernel
theorem t22_12_12 : pairs.all (test k U bs 22 12 12) = true := by decide +kernel
theorem t22_12_17 : pairs.all (test k U bs 22 12 17) = true := by decide +kernel
theorem t22_12_18 : pairs.all (test k U bs 22 12 18) = true := by decide +kernel
theorem t22_12_20 : pairs.all (test k U bs 22 12 20) = true := by decide +kernel
theorem t22_12_24 : pairs.all (test k U bs 22 12 24) = true := by decide +kernel
theorem block22_12 : pairs.all (fun b => pairs.all (test k U bs 22 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 12 b)) = true
  simp only [List.all_cons,List.all_nil,t22_12_3,t22_12_5,t22_12_6,t22_12_9,t22_12_10,t22_12_12,t22_12_17,t22_12_18,t22_12_20,t22_12_24,Bool.true_and]
theorem t22_17_3 : pairs.all (test k U bs 22 17 3) = true := by decide +kernel
theorem t22_17_5 : pairs.all (test k U bs 22 17 5) = true := by decide +kernel
theorem t22_17_6 : pairs.all (test k U bs 22 17 6) = true := by decide +kernel
theorem t22_17_9 : pairs.all (test k U bs 22 17 9) = true := by decide +kernel
theorem t22_17_10 : pairs.all (test k U bs 22 17 10) = true := by decide +kernel
theorem t22_17_12 : pairs.all (test k U bs 22 17 12) = true := by decide +kernel
theorem t22_17_17 : pairs.all (test k U bs 22 17 17) = true := by decide +kernel
theorem t22_17_18 : pairs.all (test k U bs 22 17 18) = true := by decide +kernel
theorem t22_17_20 : pairs.all (test k U bs 22 17 20) = true := by decide +kernel
theorem t22_17_24 : pairs.all (test k U bs 22 17 24) = true := by decide +kernel
theorem block22_17 : pairs.all (fun b => pairs.all (test k U bs 22 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 17 b)) = true
  simp only [List.all_cons,List.all_nil,t22_17_3,t22_17_5,t22_17_6,t22_17_9,t22_17_10,t22_17_12,t22_17_17,t22_17_18,t22_17_20,t22_17_24,Bool.true_and]
theorem t22_18_3 : pairs.all (test k U bs 22 18 3) = true := by decide +kernel
theorem t22_18_5 : pairs.all (test k U bs 22 18 5) = true := by decide +kernel
theorem t22_18_6 : pairs.all (test k U bs 22 18 6) = true := by decide +kernel
theorem t22_18_9 : pairs.all (test k U bs 22 18 9) = true := by decide +kernel
theorem t22_18_10 : pairs.all (test k U bs 22 18 10) = true := by decide +kernel
theorem t22_18_12 : pairs.all (test k U bs 22 18 12) = true := by decide +kernel
theorem t22_18_17 : pairs.all (test k U bs 22 18 17) = true := by decide +kernel
theorem t22_18_18 : pairs.all (test k U bs 22 18 18) = true := by decide +kernel
theorem t22_18_20 : pairs.all (test k U bs 22 18 20) = true := by decide +kernel
theorem t22_18_24 : pairs.all (test k U bs 22 18 24) = true := by decide +kernel
theorem block22_18 : pairs.all (fun b => pairs.all (test k U bs 22 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 18 b)) = true
  simp only [List.all_cons,List.all_nil,t22_18_3,t22_18_5,t22_18_6,t22_18_9,t22_18_10,t22_18_12,t22_18_17,t22_18_18,t22_18_20,t22_18_24,Bool.true_and]
theorem t22_20_3 : pairs.all (test k U bs 22 20 3) = true := by decide +kernel
theorem t22_20_5 : pairs.all (test k U bs 22 20 5) = true := by decide +kernel
theorem t22_20_6 : pairs.all (test k U bs 22 20 6) = true := by decide +kernel
theorem t22_20_9 : pairs.all (test k U bs 22 20 9) = true := by decide +kernel
theorem t22_20_10 : pairs.all (test k U bs 22 20 10) = true := by decide +kernel
theorem t22_20_12 : pairs.all (test k U bs 22 20 12) = true := by decide +kernel
theorem t22_20_17 : pairs.all (test k U bs 22 20 17) = true := by decide +kernel
theorem t22_20_18 : pairs.all (test k U bs 22 20 18) = true := by decide +kernel
theorem t22_20_20 : pairs.all (test k U bs 22 20 20) = true := by decide +kernel
theorem t22_20_24 : pairs.all (test k U bs 22 20 24) = true := by decide +kernel
theorem block22_20 : pairs.all (fun b => pairs.all (test k U bs 22 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 20 b)) = true
  simp only [List.all_cons,List.all_nil,t22_20_3,t22_20_5,t22_20_6,t22_20_9,t22_20_10,t22_20_12,t22_20_17,t22_20_18,t22_20_20,t22_20_24,Bool.true_and]
theorem t22_24_3 : pairs.all (test k U bs 22 24 3) = true := by decide +kernel
theorem t22_24_5 : pairs.all (test k U bs 22 24 5) = true := by decide +kernel
theorem t22_24_6 : pairs.all (test k U bs 22 24 6) = true := by decide +kernel
theorem t22_24_9 : pairs.all (test k U bs 22 24 9) = true := by decide +kernel
theorem t22_24_10 : pairs.all (test k U bs 22 24 10) = true := by decide +kernel
theorem t22_24_12 : pairs.all (test k U bs 22 24 12) = true := by decide +kernel
theorem t22_24_17 : pairs.all (test k U bs 22 24 17) = true := by decide +kernel
theorem t22_24_18 : pairs.all (test k U bs 22 24 18) = true := by decide +kernel
theorem t22_24_20 : pairs.all (test k U bs 22 24 20) = true := by decide +kernel
theorem t22_24_24 : pairs.all (test k U bs 22 24 24) = true := by decide +kernel
theorem block22_24 : pairs.all (fun b => pairs.all (test k U bs 22 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 22 24 b)) = true
  simp only [List.all_cons,List.all_nil,t22_24_3,t22_24_5,t22_24_6,t22_24_9,t22_24_10,t22_24_12,t22_24_17,t22_24_18,t22_24_20,t22_24_24,Bool.true_and]
theorem slab22 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 22 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 22 a b)) = true
  simp only [List.all_cons,List.all_nil,block22_3,block22_5,block22_6,block22_9,block22_10,block22_12,block22_17,block22_18,block22_20,block22_24,Bool.true_and]
theorem t25_3_3 : pairs.all (test k U bs 25 3 3) = true := by decide +kernel
theorem t25_3_5 : pairs.all (test k U bs 25 3 5) = true := by decide +kernel
theorem t25_3_6 : pairs.all (test k U bs 25 3 6) = true := by decide +kernel
theorem t25_3_9 : pairs.all (test k U bs 25 3 9) = true := by decide +kernel
theorem t25_3_10 : pairs.all (test k U bs 25 3 10) = true := by decide +kernel
theorem t25_3_12 : pairs.all (test k U bs 25 3 12) = true := by decide +kernel
theorem t25_3_17 : pairs.all (test k U bs 25 3 17) = true := by decide +kernel
theorem t25_3_18 : pairs.all (test k U bs 25 3 18) = true := by decide +kernel
theorem t25_3_20 : pairs.all (test k U bs 25 3 20) = true := by decide +kernel
theorem t25_3_24 : pairs.all (test k U bs 25 3 24) = true := by decide +kernel
theorem block25_3 : pairs.all (fun b => pairs.all (test k U bs 25 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 3 b)) = true
  simp only [List.all_cons,List.all_nil,t25_3_3,t25_3_5,t25_3_6,t25_3_9,t25_3_10,t25_3_12,t25_3_17,t25_3_18,t25_3_20,t25_3_24,Bool.true_and]
theorem t25_5_3 : pairs.all (test k U bs 25 5 3) = true := by decide +kernel
theorem t25_5_5 : pairs.all (test k U bs 25 5 5) = true := by decide +kernel
theorem t25_5_6 : pairs.all (test k U bs 25 5 6) = true := by decide +kernel
theorem t25_5_9 : pairs.all (test k U bs 25 5 9) = true := by decide +kernel
theorem t25_5_10 : pairs.all (test k U bs 25 5 10) = true := by decide +kernel
theorem t25_5_12 : pairs.all (test k U bs 25 5 12) = true := by decide +kernel
theorem t25_5_17 : pairs.all (test k U bs 25 5 17) = true := by decide +kernel
theorem t25_5_18 : pairs.all (test k U bs 25 5 18) = true := by decide +kernel
theorem t25_5_20 : pairs.all (test k U bs 25 5 20) = true := by decide +kernel
theorem t25_5_24 : pairs.all (test k U bs 25 5 24) = true := by decide +kernel
theorem block25_5 : pairs.all (fun b => pairs.all (test k U bs 25 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 5 b)) = true
  simp only [List.all_cons,List.all_nil,t25_5_3,t25_5_5,t25_5_6,t25_5_9,t25_5_10,t25_5_12,t25_5_17,t25_5_18,t25_5_20,t25_5_24,Bool.true_and]
theorem t25_6_3 : pairs.all (test k U bs 25 6 3) = true := by decide +kernel
theorem t25_6_5 : pairs.all (test k U bs 25 6 5) = true := by decide +kernel
theorem t25_6_6 : pairs.all (test k U bs 25 6 6) = true := by decide +kernel
theorem t25_6_9 : pairs.all (test k U bs 25 6 9) = true := by decide +kernel
theorem t25_6_10 : pairs.all (test k U bs 25 6 10) = true := by decide +kernel
theorem t25_6_12 : pairs.all (test k U bs 25 6 12) = true := by decide +kernel
theorem t25_6_17 : pairs.all (test k U bs 25 6 17) = true := by decide +kernel
theorem t25_6_18 : pairs.all (test k U bs 25 6 18) = true := by decide +kernel
theorem t25_6_20 : pairs.all (test k U bs 25 6 20) = true := by decide +kernel
theorem t25_6_24 : pairs.all (test k U bs 25 6 24) = true := by decide +kernel
theorem block25_6 : pairs.all (fun b => pairs.all (test k U bs 25 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 6 b)) = true
  simp only [List.all_cons,List.all_nil,t25_6_3,t25_6_5,t25_6_6,t25_6_9,t25_6_10,t25_6_12,t25_6_17,t25_6_18,t25_6_20,t25_6_24,Bool.true_and]
theorem t25_9_3 : pairs.all (test k U bs 25 9 3) = true := by decide +kernel
theorem t25_9_5 : pairs.all (test k U bs 25 9 5) = true := by decide +kernel
theorem t25_9_6 : pairs.all (test k U bs 25 9 6) = true := by decide +kernel
theorem t25_9_9 : pairs.all (test k U bs 25 9 9) = true := by decide +kernel
theorem t25_9_10 : pairs.all (test k U bs 25 9 10) = true := by decide +kernel
theorem t25_9_12 : pairs.all (test k U bs 25 9 12) = true := by decide +kernel
theorem t25_9_17 : pairs.all (test k U bs 25 9 17) = true := by decide +kernel
theorem t25_9_18 : pairs.all (test k U bs 25 9 18) = true := by decide +kernel
theorem t25_9_20 : pairs.all (test k U bs 25 9 20) = true := by decide +kernel
theorem t25_9_24 : pairs.all (test k U bs 25 9 24) = true := by decide +kernel
theorem block25_9 : pairs.all (fun b => pairs.all (test k U bs 25 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 9 b)) = true
  simp only [List.all_cons,List.all_nil,t25_9_3,t25_9_5,t25_9_6,t25_9_9,t25_9_10,t25_9_12,t25_9_17,t25_9_18,t25_9_20,t25_9_24,Bool.true_and]
theorem t25_10_3 : pairs.all (test k U bs 25 10 3) = true := by decide +kernel
theorem t25_10_5 : pairs.all (test k U bs 25 10 5) = true := by decide +kernel
theorem t25_10_6 : pairs.all (test k U bs 25 10 6) = true := by decide +kernel
theorem t25_10_9 : pairs.all (test k U bs 25 10 9) = true := by decide +kernel
theorem t25_10_10 : pairs.all (test k U bs 25 10 10) = true := by decide +kernel
theorem t25_10_12 : pairs.all (test k U bs 25 10 12) = true := by decide +kernel
theorem t25_10_17 : pairs.all (test k U bs 25 10 17) = true := by decide +kernel
theorem t25_10_18 : pairs.all (test k U bs 25 10 18) = true := by decide +kernel
theorem t25_10_20 : pairs.all (test k U bs 25 10 20) = true := by decide +kernel
theorem t25_10_24 : pairs.all (test k U bs 25 10 24) = true := by decide +kernel
theorem block25_10 : pairs.all (fun b => pairs.all (test k U bs 25 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 10 b)) = true
  simp only [List.all_cons,List.all_nil,t25_10_3,t25_10_5,t25_10_6,t25_10_9,t25_10_10,t25_10_12,t25_10_17,t25_10_18,t25_10_20,t25_10_24,Bool.true_and]
theorem t25_12_3 : pairs.all (test k U bs 25 12 3) = true := by decide +kernel
theorem t25_12_5 : pairs.all (test k U bs 25 12 5) = true := by decide +kernel
theorem t25_12_6 : pairs.all (test k U bs 25 12 6) = true := by decide +kernel
theorem t25_12_9 : pairs.all (test k U bs 25 12 9) = true := by decide +kernel
theorem t25_12_10 : pairs.all (test k U bs 25 12 10) = true := by decide +kernel
theorem t25_12_12 : pairs.all (test k U bs 25 12 12) = true := by decide +kernel
theorem t25_12_17 : pairs.all (test k U bs 25 12 17) = true := by decide +kernel
theorem t25_12_18 : pairs.all (test k U bs 25 12 18) = true := by decide +kernel
theorem t25_12_20 : pairs.all (test k U bs 25 12 20) = true := by decide +kernel
theorem t25_12_24 : pairs.all (test k U bs 25 12 24) = true := by decide +kernel
theorem block25_12 : pairs.all (fun b => pairs.all (test k U bs 25 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 12 b)) = true
  simp only [List.all_cons,List.all_nil,t25_12_3,t25_12_5,t25_12_6,t25_12_9,t25_12_10,t25_12_12,t25_12_17,t25_12_18,t25_12_20,t25_12_24,Bool.true_and]
theorem t25_17_3 : pairs.all (test k U bs 25 17 3) = true := by decide +kernel
theorem t25_17_5 : pairs.all (test k U bs 25 17 5) = true := by decide +kernel
theorem t25_17_6 : pairs.all (test k U bs 25 17 6) = true := by decide +kernel
theorem t25_17_9 : pairs.all (test k U bs 25 17 9) = true := by decide +kernel
theorem t25_17_10 : pairs.all (test k U bs 25 17 10) = true := by decide +kernel
theorem t25_17_12 : pairs.all (test k U bs 25 17 12) = true := by decide +kernel
theorem t25_17_17 : pairs.all (test k U bs 25 17 17) = true := by decide +kernel
theorem t25_17_18 : pairs.all (test k U bs 25 17 18) = true := by decide +kernel
theorem t25_17_20 : pairs.all (test k U bs 25 17 20) = true := by decide +kernel
theorem t25_17_24 : pairs.all (test k U bs 25 17 24) = true := by decide +kernel
theorem block25_17 : pairs.all (fun b => pairs.all (test k U bs 25 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 17 b)) = true
  simp only [List.all_cons,List.all_nil,t25_17_3,t25_17_5,t25_17_6,t25_17_9,t25_17_10,t25_17_12,t25_17_17,t25_17_18,t25_17_20,t25_17_24,Bool.true_and]
theorem t25_18_3 : pairs.all (test k U bs 25 18 3) = true := by decide +kernel
theorem t25_18_5 : pairs.all (test k U bs 25 18 5) = true := by decide +kernel
theorem t25_18_6 : pairs.all (test k U bs 25 18 6) = true := by decide +kernel
theorem t25_18_9 : pairs.all (test k U bs 25 18 9) = true := by decide +kernel
theorem t25_18_10 : pairs.all (test k U bs 25 18 10) = true := by decide +kernel
theorem t25_18_12 : pairs.all (test k U bs 25 18 12) = true := by decide +kernel
theorem t25_18_17 : pairs.all (test k U bs 25 18 17) = true := by decide +kernel
theorem t25_18_18 : pairs.all (test k U bs 25 18 18) = true := by decide +kernel
theorem t25_18_20 : pairs.all (test k U bs 25 18 20) = true := by decide +kernel
theorem t25_18_24 : pairs.all (test k U bs 25 18 24) = true := by decide +kernel
theorem block25_18 : pairs.all (fun b => pairs.all (test k U bs 25 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 18 b)) = true
  simp only [List.all_cons,List.all_nil,t25_18_3,t25_18_5,t25_18_6,t25_18_9,t25_18_10,t25_18_12,t25_18_17,t25_18_18,t25_18_20,t25_18_24,Bool.true_and]
theorem t25_20_3 : pairs.all (test k U bs 25 20 3) = true := by decide +kernel
theorem t25_20_5 : pairs.all (test k U bs 25 20 5) = true := by decide +kernel
theorem t25_20_6 : pairs.all (test k U bs 25 20 6) = true := by decide +kernel
theorem t25_20_9 : pairs.all (test k U bs 25 20 9) = true := by decide +kernel
theorem t25_20_10 : pairs.all (test k U bs 25 20 10) = true := by decide +kernel
theorem t25_20_12 : pairs.all (test k U bs 25 20 12) = true := by decide +kernel
theorem t25_20_17 : pairs.all (test k U bs 25 20 17) = true := by decide +kernel
theorem t25_20_18 : pairs.all (test k U bs 25 20 18) = true := by decide +kernel
theorem t25_20_20 : pairs.all (test k U bs 25 20 20) = true := by decide +kernel
theorem t25_20_24 : pairs.all (test k U bs 25 20 24) = true := by decide +kernel
theorem block25_20 : pairs.all (fun b => pairs.all (test k U bs 25 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 20 b)) = true
  simp only [List.all_cons,List.all_nil,t25_20_3,t25_20_5,t25_20_6,t25_20_9,t25_20_10,t25_20_12,t25_20_17,t25_20_18,t25_20_20,t25_20_24,Bool.true_and]
theorem t25_24_3 : pairs.all (test k U bs 25 24 3) = true := by decide +kernel
theorem t25_24_5 : pairs.all (test k U bs 25 24 5) = true := by decide +kernel
theorem t25_24_6 : pairs.all (test k U bs 25 24 6) = true := by decide +kernel
theorem t25_24_9 : pairs.all (test k U bs 25 24 9) = true := by decide +kernel
theorem t25_24_10 : pairs.all (test k U bs 25 24 10) = true := by decide +kernel
theorem t25_24_12 : pairs.all (test k U bs 25 24 12) = true := by decide +kernel
theorem t25_24_17 : pairs.all (test k U bs 25 24 17) = true := by decide +kernel
theorem t25_24_18 : pairs.all (test k U bs 25 24 18) = true := by decide +kernel
theorem t25_24_20 : pairs.all (test k U bs 25 24 20) = true := by decide +kernel
theorem t25_24_24 : pairs.all (test k U bs 25 24 24) = true := by decide +kernel
theorem block25_24 : pairs.all (fun b => pairs.all (test k U bs 25 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 25 24 b)) = true
  simp only [List.all_cons,List.all_nil,t25_24_3,t25_24_5,t25_24_6,t25_24_9,t25_24_10,t25_24_12,t25_24_17,t25_24_18,t25_24_20,t25_24_24,Bool.true_and]
theorem slab25 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 25 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 25 a b)) = true
  simp only [List.all_cons,List.all_nil,block25_3,block25_5,block25_6,block25_9,block25_10,block25_12,block25_17,block25_18,block25_20,block25_24,Bool.true_and]
theorem t26_3_3 : pairs.all (test k U bs 26 3 3) = true := by decide +kernel
theorem t26_3_5 : pairs.all (test k U bs 26 3 5) = true := by decide +kernel
theorem t26_3_6 : pairs.all (test k U bs 26 3 6) = true := by decide +kernel
theorem t26_3_9 : pairs.all (test k U bs 26 3 9) = true := by decide +kernel
theorem t26_3_10 : pairs.all (test k U bs 26 3 10) = true := by decide +kernel
theorem t26_3_12 : pairs.all (test k U bs 26 3 12) = true := by decide +kernel
theorem t26_3_17 : pairs.all (test k U bs 26 3 17) = true := by decide +kernel
theorem t26_3_18 : pairs.all (test k U bs 26 3 18) = true := by decide +kernel
theorem t26_3_20 : pairs.all (test k U bs 26 3 20) = true := by decide +kernel
theorem t26_3_24 : pairs.all (test k U bs 26 3 24) = true := by decide +kernel
theorem block26_3 : pairs.all (fun b => pairs.all (test k U bs 26 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 3 b)) = true
  simp only [List.all_cons,List.all_nil,t26_3_3,t26_3_5,t26_3_6,t26_3_9,t26_3_10,t26_3_12,t26_3_17,t26_3_18,t26_3_20,t26_3_24,Bool.true_and]
theorem t26_5_3 : pairs.all (test k U bs 26 5 3) = true := by decide +kernel
theorem t26_5_5 : pairs.all (test k U bs 26 5 5) = true := by decide +kernel
theorem t26_5_6 : pairs.all (test k U bs 26 5 6) = true := by decide +kernel
theorem t26_5_9 : pairs.all (test k U bs 26 5 9) = true := by decide +kernel
theorem t26_5_10 : pairs.all (test k U bs 26 5 10) = true := by decide +kernel
theorem t26_5_12 : pairs.all (test k U bs 26 5 12) = true := by decide +kernel
theorem t26_5_17 : pairs.all (test k U bs 26 5 17) = true := by decide +kernel
theorem t26_5_18 : pairs.all (test k U bs 26 5 18) = true := by decide +kernel
theorem t26_5_20 : pairs.all (test k U bs 26 5 20) = true := by decide +kernel
theorem t26_5_24 : pairs.all (test k U bs 26 5 24) = true := by decide +kernel
theorem block26_5 : pairs.all (fun b => pairs.all (test k U bs 26 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 5 b)) = true
  simp only [List.all_cons,List.all_nil,t26_5_3,t26_5_5,t26_5_6,t26_5_9,t26_5_10,t26_5_12,t26_5_17,t26_5_18,t26_5_20,t26_5_24,Bool.true_and]
theorem t26_6_3 : pairs.all (test k U bs 26 6 3) = true := by decide +kernel
theorem t26_6_5 : pairs.all (test k U bs 26 6 5) = true := by decide +kernel
theorem t26_6_6 : pairs.all (test k U bs 26 6 6) = true := by decide +kernel
theorem t26_6_9 : pairs.all (test k U bs 26 6 9) = true := by decide +kernel
theorem t26_6_10 : pairs.all (test k U bs 26 6 10) = true := by decide +kernel
theorem t26_6_12 : pairs.all (test k U bs 26 6 12) = true := by decide +kernel
theorem t26_6_17 : pairs.all (test k U bs 26 6 17) = true := by decide +kernel
theorem t26_6_18 : pairs.all (test k U bs 26 6 18) = true := by decide +kernel
theorem t26_6_20 : pairs.all (test k U bs 26 6 20) = true := by decide +kernel
theorem t26_6_24 : pairs.all (test k U bs 26 6 24) = true := by decide +kernel
theorem block26_6 : pairs.all (fun b => pairs.all (test k U bs 26 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 6 b)) = true
  simp only [List.all_cons,List.all_nil,t26_6_3,t26_6_5,t26_6_6,t26_6_9,t26_6_10,t26_6_12,t26_6_17,t26_6_18,t26_6_20,t26_6_24,Bool.true_and]
theorem t26_9_3 : pairs.all (test k U bs 26 9 3) = true := by decide +kernel
theorem t26_9_5 : pairs.all (test k U bs 26 9 5) = true := by decide +kernel
theorem t26_9_6 : pairs.all (test k U bs 26 9 6) = true := by decide +kernel
theorem t26_9_9 : pairs.all (test k U bs 26 9 9) = true := by decide +kernel
theorem t26_9_10 : pairs.all (test k U bs 26 9 10) = true := by decide +kernel
theorem t26_9_12 : pairs.all (test k U bs 26 9 12) = true := by decide +kernel
theorem t26_9_17 : pairs.all (test k U bs 26 9 17) = true := by decide +kernel
theorem t26_9_18 : pairs.all (test k U bs 26 9 18) = true := by decide +kernel
theorem t26_9_20 : pairs.all (test k U bs 26 9 20) = true := by decide +kernel
theorem t26_9_24 : pairs.all (test k U bs 26 9 24) = true := by decide +kernel
theorem block26_9 : pairs.all (fun b => pairs.all (test k U bs 26 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 9 b)) = true
  simp only [List.all_cons,List.all_nil,t26_9_3,t26_9_5,t26_9_6,t26_9_9,t26_9_10,t26_9_12,t26_9_17,t26_9_18,t26_9_20,t26_9_24,Bool.true_and]
theorem t26_10_3 : pairs.all (test k U bs 26 10 3) = true := by decide +kernel
theorem t26_10_5 : pairs.all (test k U bs 26 10 5) = true := by decide +kernel
theorem t26_10_6 : pairs.all (test k U bs 26 10 6) = true := by decide +kernel
theorem t26_10_9 : pairs.all (test k U bs 26 10 9) = true := by decide +kernel
theorem t26_10_10 : pairs.all (test k U bs 26 10 10) = true := by decide +kernel
theorem t26_10_12 : pairs.all (test k U bs 26 10 12) = true := by decide +kernel
theorem t26_10_17 : pairs.all (test k U bs 26 10 17) = true := by decide +kernel
theorem t26_10_18 : pairs.all (test k U bs 26 10 18) = true := by decide +kernel
theorem t26_10_20 : pairs.all (test k U bs 26 10 20) = true := by decide +kernel
theorem t26_10_24 : pairs.all (test k U bs 26 10 24) = true := by decide +kernel
theorem block26_10 : pairs.all (fun b => pairs.all (test k U bs 26 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 10 b)) = true
  simp only [List.all_cons,List.all_nil,t26_10_3,t26_10_5,t26_10_6,t26_10_9,t26_10_10,t26_10_12,t26_10_17,t26_10_18,t26_10_20,t26_10_24,Bool.true_and]
theorem t26_12_3 : pairs.all (test k U bs 26 12 3) = true := by decide +kernel
theorem t26_12_5 : pairs.all (test k U bs 26 12 5) = true := by decide +kernel
theorem t26_12_6 : pairs.all (test k U bs 26 12 6) = true := by decide +kernel
theorem t26_12_9 : pairs.all (test k U bs 26 12 9) = true := by decide +kernel
theorem t26_12_10 : pairs.all (test k U bs 26 12 10) = true := by decide +kernel
theorem t26_12_12 : pairs.all (test k U bs 26 12 12) = true := by decide +kernel
theorem t26_12_17 : pairs.all (test k U bs 26 12 17) = true := by decide +kernel
theorem t26_12_18 : pairs.all (test k U bs 26 12 18) = true := by decide +kernel
theorem t26_12_20 : pairs.all (test k U bs 26 12 20) = true := by decide +kernel
theorem t26_12_24 : pairs.all (test k U bs 26 12 24) = true := by decide +kernel
theorem block26_12 : pairs.all (fun b => pairs.all (test k U bs 26 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 12 b)) = true
  simp only [List.all_cons,List.all_nil,t26_12_3,t26_12_5,t26_12_6,t26_12_9,t26_12_10,t26_12_12,t26_12_17,t26_12_18,t26_12_20,t26_12_24,Bool.true_and]
theorem t26_17_3 : pairs.all (test k U bs 26 17 3) = true := by decide +kernel
theorem t26_17_5 : pairs.all (test k U bs 26 17 5) = true := by decide +kernel
theorem t26_17_6 : pairs.all (test k U bs 26 17 6) = true := by decide +kernel
theorem t26_17_9 : pairs.all (test k U bs 26 17 9) = true := by decide +kernel
theorem t26_17_10 : pairs.all (test k U bs 26 17 10) = true := by decide +kernel
theorem t26_17_12 : pairs.all (test k U bs 26 17 12) = true := by decide +kernel
theorem t26_17_17 : pairs.all (test k U bs 26 17 17) = true := by decide +kernel
theorem t26_17_18 : pairs.all (test k U bs 26 17 18) = true := by decide +kernel
theorem t26_17_20 : pairs.all (test k U bs 26 17 20) = true := by decide +kernel
theorem t26_17_24 : pairs.all (test k U bs 26 17 24) = true := by decide +kernel
theorem block26_17 : pairs.all (fun b => pairs.all (test k U bs 26 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 17 b)) = true
  simp only [List.all_cons,List.all_nil,t26_17_3,t26_17_5,t26_17_6,t26_17_9,t26_17_10,t26_17_12,t26_17_17,t26_17_18,t26_17_20,t26_17_24,Bool.true_and]
theorem t26_18_3 : pairs.all (test k U bs 26 18 3) = true := by decide +kernel
theorem t26_18_5 : pairs.all (test k U bs 26 18 5) = true := by decide +kernel
theorem t26_18_6 : pairs.all (test k U bs 26 18 6) = true := by decide +kernel
theorem t26_18_9 : pairs.all (test k U bs 26 18 9) = true := by decide +kernel
theorem t26_18_10 : pairs.all (test k U bs 26 18 10) = true := by decide +kernel
theorem t26_18_12 : pairs.all (test k U bs 26 18 12) = true := by decide +kernel
theorem t26_18_17 : pairs.all (test k U bs 26 18 17) = true := by decide +kernel
theorem t26_18_18 : pairs.all (test k U bs 26 18 18) = true := by decide +kernel
theorem t26_18_20 : pairs.all (test k U bs 26 18 20) = true := by decide +kernel
theorem t26_18_24 : pairs.all (test k U bs 26 18 24) = true := by decide +kernel
theorem block26_18 : pairs.all (fun b => pairs.all (test k U bs 26 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 18 b)) = true
  simp only [List.all_cons,List.all_nil,t26_18_3,t26_18_5,t26_18_6,t26_18_9,t26_18_10,t26_18_12,t26_18_17,t26_18_18,t26_18_20,t26_18_24,Bool.true_and]
theorem t26_20_3 : pairs.all (test k U bs 26 20 3) = true := by decide +kernel
theorem t26_20_5 : pairs.all (test k U bs 26 20 5) = true := by decide +kernel
theorem t26_20_6 : pairs.all (test k U bs 26 20 6) = true := by decide +kernel
theorem t26_20_9 : pairs.all (test k U bs 26 20 9) = true := by decide +kernel
theorem t26_20_10 : pairs.all (test k U bs 26 20 10) = true := by decide +kernel
theorem t26_20_12 : pairs.all (test k U bs 26 20 12) = true := by decide +kernel
theorem t26_20_17 : pairs.all (test k U bs 26 20 17) = true := by decide +kernel
theorem t26_20_18 : pairs.all (test k U bs 26 20 18) = true := by decide +kernel
theorem t26_20_20 : pairs.all (test k U bs 26 20 20) = true := by decide +kernel
theorem t26_20_24 : pairs.all (test k U bs 26 20 24) = true := by decide +kernel
theorem block26_20 : pairs.all (fun b => pairs.all (test k U bs 26 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 20 b)) = true
  simp only [List.all_cons,List.all_nil,t26_20_3,t26_20_5,t26_20_6,t26_20_9,t26_20_10,t26_20_12,t26_20_17,t26_20_18,t26_20_20,t26_20_24,Bool.true_and]
theorem t26_24_3 : pairs.all (test k U bs 26 24 3) = true := by decide +kernel
theorem t26_24_5 : pairs.all (test k U bs 26 24 5) = true := by decide +kernel
theorem t26_24_6 : pairs.all (test k U bs 26 24 6) = true := by decide +kernel
theorem t26_24_9 : pairs.all (test k U bs 26 24 9) = true := by decide +kernel
theorem t26_24_10 : pairs.all (test k U bs 26 24 10) = true := by decide +kernel
theorem t26_24_12 : pairs.all (test k U bs 26 24 12) = true := by decide +kernel
theorem t26_24_17 : pairs.all (test k U bs 26 24 17) = true := by decide +kernel
theorem t26_24_18 : pairs.all (test k U bs 26 24 18) = true := by decide +kernel
theorem t26_24_20 : pairs.all (test k U bs 26 24 20) = true := by decide +kernel
theorem t26_24_24 : pairs.all (test k U bs 26 24 24) = true := by decide +kernel
theorem block26_24 : pairs.all (fun b => pairs.all (test k U bs 26 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 26 24 b)) = true
  simp only [List.all_cons,List.all_nil,t26_24_3,t26_24_5,t26_24_6,t26_24_9,t26_24_10,t26_24_12,t26_24_17,t26_24_18,t26_24_20,t26_24_24,Bool.true_and]
theorem slab26 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 26 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 26 a b)) = true
  simp only [List.all_cons,List.all_nil,block26_3,block26_5,block26_6,block26_9,block26_10,block26_12,block26_17,block26_18,block26_20,block26_24,Bool.true_and]
theorem t28_3_3 : pairs.all (test k U bs 28 3 3) = true := by decide +kernel
theorem t28_3_5 : pairs.all (test k U bs 28 3 5) = true := by decide +kernel
theorem t28_3_6 : pairs.all (test k U bs 28 3 6) = true := by decide +kernel
theorem t28_3_9 : pairs.all (test k U bs 28 3 9) = true := by decide +kernel
theorem t28_3_10 : pairs.all (test k U bs 28 3 10) = true := by decide +kernel
theorem t28_3_12 : pairs.all (test k U bs 28 3 12) = true := by decide +kernel
theorem t28_3_17 : pairs.all (test k U bs 28 3 17) = true := by decide +kernel
theorem t28_3_18 : pairs.all (test k U bs 28 3 18) = true := by decide +kernel
theorem t28_3_20 : pairs.all (test k U bs 28 3 20) = true := by decide +kernel
theorem t28_3_24 : pairs.all (test k U bs 28 3 24) = true := by decide +kernel
theorem block28_3 : pairs.all (fun b => pairs.all (test k U bs 28 3 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 3 b)) = true
  simp only [List.all_cons,List.all_nil,t28_3_3,t28_3_5,t28_3_6,t28_3_9,t28_3_10,t28_3_12,t28_3_17,t28_3_18,t28_3_20,t28_3_24,Bool.true_and]
theorem t28_5_3 : pairs.all (test k U bs 28 5 3) = true := by decide +kernel
theorem t28_5_5 : pairs.all (test k U bs 28 5 5) = true := by decide +kernel
theorem t28_5_6 : pairs.all (test k U bs 28 5 6) = true := by decide +kernel
theorem t28_5_9 : pairs.all (test k U bs 28 5 9) = true := by decide +kernel
theorem t28_5_10 : pairs.all (test k U bs 28 5 10) = true := by decide +kernel
theorem t28_5_12 : pairs.all (test k U bs 28 5 12) = true := by decide +kernel
theorem t28_5_17 : pairs.all (test k U bs 28 5 17) = true := by decide +kernel
theorem t28_5_18 : pairs.all (test k U bs 28 5 18) = true := by decide +kernel
theorem t28_5_20 : pairs.all (test k U bs 28 5 20) = true := by decide +kernel
theorem t28_5_24 : pairs.all (test k U bs 28 5 24) = true := by decide +kernel
theorem block28_5 : pairs.all (fun b => pairs.all (test k U bs 28 5 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 5 b)) = true
  simp only [List.all_cons,List.all_nil,t28_5_3,t28_5_5,t28_5_6,t28_5_9,t28_5_10,t28_5_12,t28_5_17,t28_5_18,t28_5_20,t28_5_24,Bool.true_and]
theorem t28_6_3 : pairs.all (test k U bs 28 6 3) = true := by decide +kernel
theorem t28_6_5 : pairs.all (test k U bs 28 6 5) = true := by decide +kernel
theorem t28_6_6 : pairs.all (test k U bs 28 6 6) = true := by decide +kernel
theorem t28_6_9 : pairs.all (test k U bs 28 6 9) = true := by decide +kernel
theorem t28_6_10 : pairs.all (test k U bs 28 6 10) = true := by decide +kernel
theorem t28_6_12 : pairs.all (test k U bs 28 6 12) = true := by decide +kernel
theorem t28_6_17 : pairs.all (test k U bs 28 6 17) = true := by decide +kernel
theorem t28_6_18 : pairs.all (test k U bs 28 6 18) = true := by decide +kernel
theorem t28_6_20 : pairs.all (test k U bs 28 6 20) = true := by decide +kernel
theorem t28_6_24 : pairs.all (test k U bs 28 6 24) = true := by decide +kernel
theorem block28_6 : pairs.all (fun b => pairs.all (test k U bs 28 6 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 6 b)) = true
  simp only [List.all_cons,List.all_nil,t28_6_3,t28_6_5,t28_6_6,t28_6_9,t28_6_10,t28_6_12,t28_6_17,t28_6_18,t28_6_20,t28_6_24,Bool.true_and]
theorem t28_9_3 : pairs.all (test k U bs 28 9 3) = true := by decide +kernel
theorem t28_9_5 : pairs.all (test k U bs 28 9 5) = true := by decide +kernel
theorem t28_9_6 : pairs.all (test k U bs 28 9 6) = true := by decide +kernel
theorem t28_9_9 : pairs.all (test k U bs 28 9 9) = true := by decide +kernel
theorem t28_9_10 : pairs.all (test k U bs 28 9 10) = true := by decide +kernel
theorem t28_9_12 : pairs.all (test k U bs 28 9 12) = true := by decide +kernel
theorem t28_9_17 : pairs.all (test k U bs 28 9 17) = true := by decide +kernel
theorem t28_9_18 : pairs.all (test k U bs 28 9 18) = true := by decide +kernel
theorem t28_9_20 : pairs.all (test k U bs 28 9 20) = true := by decide +kernel
theorem t28_9_24 : pairs.all (test k U bs 28 9 24) = true := by decide +kernel
theorem block28_9 : pairs.all (fun b => pairs.all (test k U bs 28 9 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 9 b)) = true
  simp only [List.all_cons,List.all_nil,t28_9_3,t28_9_5,t28_9_6,t28_9_9,t28_9_10,t28_9_12,t28_9_17,t28_9_18,t28_9_20,t28_9_24,Bool.true_and]
theorem t28_10_3 : pairs.all (test k U bs 28 10 3) = true := by decide +kernel
theorem t28_10_5 : pairs.all (test k U bs 28 10 5) = true := by decide +kernel
theorem t28_10_6 : pairs.all (test k U bs 28 10 6) = true := by decide +kernel
theorem t28_10_9 : pairs.all (test k U bs 28 10 9) = true := by decide +kernel
theorem t28_10_10 : pairs.all (test k U bs 28 10 10) = true := by decide +kernel
theorem t28_10_12 : pairs.all (test k U bs 28 10 12) = true := by decide +kernel
theorem t28_10_17 : pairs.all (test k U bs 28 10 17) = true := by decide +kernel
theorem t28_10_18 : pairs.all (test k U bs 28 10 18) = true := by decide +kernel
theorem t28_10_20 : pairs.all (test k U bs 28 10 20) = true := by decide +kernel
theorem t28_10_24 : pairs.all (test k U bs 28 10 24) = true := by decide +kernel
theorem block28_10 : pairs.all (fun b => pairs.all (test k U bs 28 10 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 10 b)) = true
  simp only [List.all_cons,List.all_nil,t28_10_3,t28_10_5,t28_10_6,t28_10_9,t28_10_10,t28_10_12,t28_10_17,t28_10_18,t28_10_20,t28_10_24,Bool.true_and]
theorem t28_12_3 : pairs.all (test k U bs 28 12 3) = true := by decide +kernel
theorem t28_12_5 : pairs.all (test k U bs 28 12 5) = true := by decide +kernel
theorem t28_12_6 : pairs.all (test k U bs 28 12 6) = true := by decide +kernel
theorem t28_12_9 : pairs.all (test k U bs 28 12 9) = true := by decide +kernel
theorem t28_12_10 : pairs.all (test k U bs 28 12 10) = true := by decide +kernel
theorem t28_12_12 : pairs.all (test k U bs 28 12 12) = true := by decide +kernel
theorem t28_12_17 : pairs.all (test k U bs 28 12 17) = true := by decide +kernel
theorem t28_12_18 : pairs.all (test k U bs 28 12 18) = true := by decide +kernel
theorem t28_12_20 : pairs.all (test k U bs 28 12 20) = true := by decide +kernel
theorem t28_12_24 : pairs.all (test k U bs 28 12 24) = true := by decide +kernel
theorem block28_12 : pairs.all (fun b => pairs.all (test k U bs 28 12 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 12 b)) = true
  simp only [List.all_cons,List.all_nil,t28_12_3,t28_12_5,t28_12_6,t28_12_9,t28_12_10,t28_12_12,t28_12_17,t28_12_18,t28_12_20,t28_12_24,Bool.true_and]
theorem t28_17_3 : pairs.all (test k U bs 28 17 3) = true := by decide +kernel
theorem t28_17_5 : pairs.all (test k U bs 28 17 5) = true := by decide +kernel
theorem t28_17_6 : pairs.all (test k U bs 28 17 6) = true := by decide +kernel
theorem t28_17_9 : pairs.all (test k U bs 28 17 9) = true := by decide +kernel
theorem t28_17_10 : pairs.all (test k U bs 28 17 10) = true := by decide +kernel
theorem t28_17_12 : pairs.all (test k U bs 28 17 12) = true := by decide +kernel
theorem t28_17_17 : pairs.all (test k U bs 28 17 17) = true := by decide +kernel
theorem t28_17_18 : pairs.all (test k U bs 28 17 18) = true := by decide +kernel
theorem t28_17_20 : pairs.all (test k U bs 28 17 20) = true := by decide +kernel
theorem t28_17_24 : pairs.all (test k U bs 28 17 24) = true := by decide +kernel
theorem block28_17 : pairs.all (fun b => pairs.all (test k U bs 28 17 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 17 b)) = true
  simp only [List.all_cons,List.all_nil,t28_17_3,t28_17_5,t28_17_6,t28_17_9,t28_17_10,t28_17_12,t28_17_17,t28_17_18,t28_17_20,t28_17_24,Bool.true_and]
theorem t28_18_3 : pairs.all (test k U bs 28 18 3) = true := by decide +kernel
theorem t28_18_5 : pairs.all (test k U bs 28 18 5) = true := by decide +kernel
theorem t28_18_6 : pairs.all (test k U bs 28 18 6) = true := by decide +kernel
theorem t28_18_9 : pairs.all (test k U bs 28 18 9) = true := by decide +kernel
theorem t28_18_10 : pairs.all (test k U bs 28 18 10) = true := by decide +kernel
theorem t28_18_12 : pairs.all (test k U bs 28 18 12) = true := by decide +kernel
theorem t28_18_17 : pairs.all (test k U bs 28 18 17) = true := by decide +kernel
theorem t28_18_18 : pairs.all (test k U bs 28 18 18) = true := by decide +kernel
theorem t28_18_20 : pairs.all (test k U bs 28 18 20) = true := by decide +kernel
theorem t28_18_24 : pairs.all (test k U bs 28 18 24) = true := by decide +kernel
theorem block28_18 : pairs.all (fun b => pairs.all (test k U bs 28 18 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 18 b)) = true
  simp only [List.all_cons,List.all_nil,t28_18_3,t28_18_5,t28_18_6,t28_18_9,t28_18_10,t28_18_12,t28_18_17,t28_18_18,t28_18_20,t28_18_24,Bool.true_and]
theorem t28_20_3 : pairs.all (test k U bs 28 20 3) = true := by decide +kernel
theorem t28_20_5 : pairs.all (test k U bs 28 20 5) = true := by decide +kernel
theorem t28_20_6 : pairs.all (test k U bs 28 20 6) = true := by decide +kernel
theorem t28_20_9 : pairs.all (test k U bs 28 20 9) = true := by decide +kernel
theorem t28_20_10 : pairs.all (test k U bs 28 20 10) = true := by decide +kernel
theorem t28_20_12 : pairs.all (test k U bs 28 20 12) = true := by decide +kernel
theorem t28_20_17 : pairs.all (test k U bs 28 20 17) = true := by decide +kernel
theorem t28_20_18 : pairs.all (test k U bs 28 20 18) = true := by decide +kernel
theorem t28_20_20 : pairs.all (test k U bs 28 20 20) = true := by decide +kernel
theorem t28_20_24 : pairs.all (test k U bs 28 20 24) = true := by decide +kernel
theorem block28_20 : pairs.all (fun b => pairs.all (test k U bs 28 20 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 20 b)) = true
  simp only [List.all_cons,List.all_nil,t28_20_3,t28_20_5,t28_20_6,t28_20_9,t28_20_10,t28_20_12,t28_20_17,t28_20_18,t28_20_20,t28_20_24,Bool.true_and]
theorem t28_24_3 : pairs.all (test k U bs 28 24 3) = true := by decide +kernel
theorem t28_24_5 : pairs.all (test k U bs 28 24 5) = true := by decide +kernel
theorem t28_24_6 : pairs.all (test k U bs 28 24 6) = true := by decide +kernel
theorem t28_24_9 : pairs.all (test k U bs 28 24 9) = true := by decide +kernel
theorem t28_24_10 : pairs.all (test k U bs 28 24 10) = true := by decide +kernel
theorem t28_24_12 : pairs.all (test k U bs 28 24 12) = true := by decide +kernel
theorem t28_24_17 : pairs.all (test k U bs 28 24 17) = true := by decide +kernel
theorem t28_24_18 : pairs.all (test k U bs 28 24 18) = true := by decide +kernel
theorem t28_24_20 : pairs.all (test k U bs 28 24 20) = true := by decide +kernel
theorem t28_24_24 : pairs.all (test k U bs 28 24 24) = true := by decide +kernel
theorem block28_24 : pairs.all (fun b => pairs.all (test k U bs 28 24 b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun b => pairs.all (test k U bs 28 24 b)) = true
  simp only [List.all_cons,List.all_nil,t28_24_3,t28_24_5,t28_24_6,t28_24_9,t28_24_10,t28_24_12,t28_24_17,t28_24_18,t28_24_20,t28_24_24,Bool.true_and]
theorem slab28 : pairs.all (fun a => pairs.all fun b => pairs.all (test k U bs 28 a b)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun a => pairs.all fun b => pairs.all (test k U bs 28 a b)) = true
  simp only [List.all_cons,List.all_nil,block28_3,block28_5,block28_6,block28_9,block28_10,block28_12,block28_17,block28_18,block28_20,block28_24,Bool.true_and]
theorem complete : triples.all (fun s => pairs.all fun a => pairs.all fun b => pairs.all (test k U bs s a b)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun s => pairs.all fun a => pairs.all fun b => pairs.all (test k U bs s a b)) = true
  simp only [List.all_cons,List.all_nil,slab7,slab11,slab13,slab14,slab19,slab21,slab22,slab25,slab26,slab28,Bool.true_and]
theorem verified : check k U bs = true := complete
end PC000657.Edge.Private.Child.C321
#print axioms PC000657.Edge.Private.Child.C321.verified
