module
public import EdgeSingleParams
public import EdgeCubeTests
@[expose] public section
namespace PC000657.Edge.OneDiag.Run
open Private (M)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem x30_7_3_7 : Private.pairs.all (test U bs 30 7 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_3_11 : Private.pairs.all (test U bs 30 7 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_3_13 : Private.pairs.all (test U bs 30 7 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_3_14 : Private.pairs.all (test U bs 30 7 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_3_19 : Private.pairs.all (test U bs 30 7 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_3_21 : Private.pairs.all (test U bs 30 7 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_3_22 : Private.pairs.all (test U bs 30 7 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_3_25 : Private.pairs.all (test U bs 30 7 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_3_26 : Private.pairs.all (test U bs 30 7 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_3_28 : Private.pairs.all (test U bs 30 7 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_3_7,x30_7_3_11,x30_7_3_13,x30_7_3_14,x30_7_3_19,x30_7_3_21,x30_7_3_22,x30_7_3_25,x30_7_3_26,x30_7_3_28,Bool.true_and]
theorem x30_7_5_7 : Private.pairs.all (test U bs 30 7 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_5_11 : Private.pairs.all (test U bs 30 7 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_5_13 : Private.pairs.all (test U bs 30 7 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_5_14 : Private.pairs.all (test U bs 30 7 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_5_19 : Private.pairs.all (test U bs 30 7 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_5_21 : Private.pairs.all (test U bs 30 7 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_5_22 : Private.pairs.all (test U bs 30 7 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_5_25 : Private.pairs.all (test U bs 30 7 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_5_26 : Private.pairs.all (test U bs 30 7 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_5_28 : Private.pairs.all (test U bs 30 7 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_5_7,x30_7_5_11,x30_7_5_13,x30_7_5_14,x30_7_5_19,x30_7_5_21,x30_7_5_22,x30_7_5_25,x30_7_5_26,x30_7_5_28,Bool.true_and]
theorem x30_7_6_7 : Private.pairs.all (test U bs 30 7 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_6_11 : Private.pairs.all (test U bs 30 7 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_6_13 : Private.pairs.all (test U bs 30 7 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_6_14 : Private.pairs.all (test U bs 30 7 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_6_19 : Private.pairs.all (test U bs 30 7 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_6_21 : Private.pairs.all (test U bs 30 7 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_6_22 : Private.pairs.all (test U bs 30 7 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_6_25 : Private.pairs.all (test U bs 30 7 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_6_26 : Private.pairs.all (test U bs 30 7 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_6_28 : Private.pairs.all (test U bs 30 7 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_6_7,x30_7_6_11,x30_7_6_13,x30_7_6_14,x30_7_6_19,x30_7_6_21,x30_7_6_22,x30_7_6_25,x30_7_6_26,x30_7_6_28,Bool.true_and]
theorem x30_7_9_7 : Private.pairs.all (test U bs 30 7 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_9_11 : Private.pairs.all (test U bs 30 7 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_9_13 : Private.pairs.all (test U bs 30 7 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_9_14 : Private.pairs.all (test U bs 30 7 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_9_19 : Private.pairs.all (test U bs 30 7 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_9_21 : Private.pairs.all (test U bs 30 7 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_9_22 : Private.pairs.all (test U bs 30 7 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_9_25 : Private.pairs.all (test U bs 30 7 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_9_26 : Private.pairs.all (test U bs 30 7 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_9_28 : Private.pairs.all (test U bs 30 7 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_9_7,x30_7_9_11,x30_7_9_13,x30_7_9_14,x30_7_9_19,x30_7_9_21,x30_7_9_22,x30_7_9_25,x30_7_9_26,x30_7_9_28,Bool.true_and]
theorem x30_7_10_7 : Private.pairs.all (test U bs 30 7 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_10_11 : Private.pairs.all (test U bs 30 7 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_10_13 : Private.pairs.all (test U bs 30 7 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_10_14 : Private.pairs.all (test U bs 30 7 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_10_19 : Private.pairs.all (test U bs 30 7 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_10_21 : Private.pairs.all (test U bs 30 7 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_10_22 : Private.pairs.all (test U bs 30 7 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_10_25 : Private.pairs.all (test U bs 30 7 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_10_26 : Private.pairs.all (test U bs 30 7 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_10_28 : Private.pairs.all (test U bs 30 7 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_10_7,x30_7_10_11,x30_7_10_13,x30_7_10_14,x30_7_10_19,x30_7_10_21,x30_7_10_22,x30_7_10_25,x30_7_10_26,x30_7_10_28,Bool.true_and]
theorem x30_7_12_7 : Private.pairs.all (test U bs 30 7 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_12_11 : Private.pairs.all (test U bs 30 7 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_12_13 : Private.pairs.all (test U bs 30 7 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_12_14 : Private.pairs.all (test U bs 30 7 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_12_19 : Private.pairs.all (test U bs 30 7 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_12_21 : Private.pairs.all (test U bs 30 7 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_12_22 : Private.pairs.all (test U bs 30 7 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_12_25 : Private.pairs.all (test U bs 30 7 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_12_26 : Private.pairs.all (test U bs 30 7 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_12_28 : Private.pairs.all (test U bs 30 7 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_12_7,x30_7_12_11,x30_7_12_13,x30_7_12_14,x30_7_12_19,x30_7_12_21,x30_7_12_22,x30_7_12_25,x30_7_12_26,x30_7_12_28,Bool.true_and]
theorem x30_7_17_7 : Private.pairs.all (test U bs 30 7 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_17_11 : Private.pairs.all (test U bs 30 7 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_17_13 : Private.pairs.all (test U bs 30 7 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_17_14 : Private.pairs.all (test U bs 30 7 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_17_19 : Private.pairs.all (test U bs 30 7 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_17_21 : Private.pairs.all (test U bs 30 7 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_17_22 : Private.pairs.all (test U bs 30 7 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_17_25 : Private.pairs.all (test U bs 30 7 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_17_26 : Private.pairs.all (test U bs 30 7 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_17_28 : Private.pairs.all (test U bs 30 7 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_17_7,x30_7_17_11,x30_7_17_13,x30_7_17_14,x30_7_17_19,x30_7_17_21,x30_7_17_22,x30_7_17_25,x30_7_17_26,x30_7_17_28,Bool.true_and]
theorem x30_7_18_7 : Private.pairs.all (test U bs 30 7 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_18_11 : Private.pairs.all (test U bs 30 7 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_18_13 : Private.pairs.all (test U bs 30 7 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_18_14 : Private.pairs.all (test U bs 30 7 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_18_19 : Private.pairs.all (test U bs 30 7 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_18_21 : Private.pairs.all (test U bs 30 7 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_18_22 : Private.pairs.all (test U bs 30 7 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_18_25 : Private.pairs.all (test U bs 30 7 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_18_26 : Private.pairs.all (test U bs 30 7 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_18_28 : Private.pairs.all (test U bs 30 7 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_18_7,x30_7_18_11,x30_7_18_13,x30_7_18_14,x30_7_18_19,x30_7_18_21,x30_7_18_22,x30_7_18_25,x30_7_18_26,x30_7_18_28,Bool.true_and]
theorem x30_7_20_7 : Private.pairs.all (test U bs 30 7 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_20_11 : Private.pairs.all (test U bs 30 7 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_20_13 : Private.pairs.all (test U bs 30 7 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_20_14 : Private.pairs.all (test U bs 30 7 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_20_19 : Private.pairs.all (test U bs 30 7 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_20_21 : Private.pairs.all (test U bs 30 7 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_20_22 : Private.pairs.all (test U bs 30 7 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_20_25 : Private.pairs.all (test U bs 30 7 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_20_26 : Private.pairs.all (test U bs 30 7 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_20_28 : Private.pairs.all (test U bs 30 7 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_20_7,x30_7_20_11,x30_7_20_13,x30_7_20_14,x30_7_20_19,x30_7_20_21,x30_7_20_22,x30_7_20_25,x30_7_20_26,x30_7_20_28,Bool.true_and]
theorem x30_7_24_7 : Private.pairs.all (test U bs 30 7 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_7_24_11 : Private.pairs.all (test U bs 30 7 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_7_24_13 : Private.pairs.all (test U bs 30 7 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_7_24_14 : Private.pairs.all (test U bs 30 7 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_7_24_19 : Private.pairs.all (test U bs 30 7 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_7_24_21 : Private.pairs.all (test U bs 30 7 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_7_24_22 : Private.pairs.all (test U bs 30 7 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_7_24_25 : Private.pairs.all (test U bs 30 7 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_7_24_26 : Private.pairs.all (test U bs 30 7 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_7_24_28 : Private.pairs.all (test U bs 30 7 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_7_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 7 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 7 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_7_24_7,x30_7_24_11,x30_7_24_13,x30_7_24_14,x30_7_24_19,x30_7_24_21,x30_7_24_22,x30_7_24_25,x30_7_24_26,x30_7_24_28,Bool.true_and]
theorem z30_7 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 7 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 7 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_7_3,y30_7_5,y30_7_6,y30_7_9,y30_7_10,y30_7_12,y30_7_17,y30_7_18,y30_7_20,y30_7_24,Bool.true_and]
theorem x30_11_3_7 : Private.pairs.all (test U bs 30 11 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_3_11 : Private.pairs.all (test U bs 30 11 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_3_13 : Private.pairs.all (test U bs 30 11 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_3_14 : Private.pairs.all (test U bs 30 11 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_3_19 : Private.pairs.all (test U bs 30 11 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_3_21 : Private.pairs.all (test U bs 30 11 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_3_22 : Private.pairs.all (test U bs 30 11 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_3_25 : Private.pairs.all (test U bs 30 11 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_3_26 : Private.pairs.all (test U bs 30 11 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_3_28 : Private.pairs.all (test U bs 30 11 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_3_7,x30_11_3_11,x30_11_3_13,x30_11_3_14,x30_11_3_19,x30_11_3_21,x30_11_3_22,x30_11_3_25,x30_11_3_26,x30_11_3_28,Bool.true_and]
theorem x30_11_5_7 : Private.pairs.all (test U bs 30 11 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_5_11 : Private.pairs.all (test U bs 30 11 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_5_13 : Private.pairs.all (test U bs 30 11 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_5_14 : Private.pairs.all (test U bs 30 11 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_5_19 : Private.pairs.all (test U bs 30 11 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_5_21 : Private.pairs.all (test U bs 30 11 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_5_22 : Private.pairs.all (test U bs 30 11 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_5_25 : Private.pairs.all (test U bs 30 11 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_5_26 : Private.pairs.all (test U bs 30 11 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_5_28 : Private.pairs.all (test U bs 30 11 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_5_7,x30_11_5_11,x30_11_5_13,x30_11_5_14,x30_11_5_19,x30_11_5_21,x30_11_5_22,x30_11_5_25,x30_11_5_26,x30_11_5_28,Bool.true_and]
theorem x30_11_6_7 : Private.pairs.all (test U bs 30 11 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_6_11 : Private.pairs.all (test U bs 30 11 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_6_13 : Private.pairs.all (test U bs 30 11 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_6_14 : Private.pairs.all (test U bs 30 11 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_6_19 : Private.pairs.all (test U bs 30 11 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_6_21 : Private.pairs.all (test U bs 30 11 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_6_22 : Private.pairs.all (test U bs 30 11 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_6_25 : Private.pairs.all (test U bs 30 11 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_6_26 : Private.pairs.all (test U bs 30 11 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_6_28 : Private.pairs.all (test U bs 30 11 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_6_7,x30_11_6_11,x30_11_6_13,x30_11_6_14,x30_11_6_19,x30_11_6_21,x30_11_6_22,x30_11_6_25,x30_11_6_26,x30_11_6_28,Bool.true_and]
theorem x30_11_9_7 : Private.pairs.all (test U bs 30 11 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_9_11 : Private.pairs.all (test U bs 30 11 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_9_13 : Private.pairs.all (test U bs 30 11 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_9_14 : Private.pairs.all (test U bs 30 11 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_9_19 : Private.pairs.all (test U bs 30 11 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_9_21 : Private.pairs.all (test U bs 30 11 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_9_22 : Private.pairs.all (test U bs 30 11 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_9_25 : Private.pairs.all (test U bs 30 11 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_9_26 : Private.pairs.all (test U bs 30 11 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_9_28 : Private.pairs.all (test U bs 30 11 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_9_7,x30_11_9_11,x30_11_9_13,x30_11_9_14,x30_11_9_19,x30_11_9_21,x30_11_9_22,x30_11_9_25,x30_11_9_26,x30_11_9_28,Bool.true_and]
theorem x30_11_10_7 : Private.pairs.all (test U bs 30 11 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_10_11 : Private.pairs.all (test U bs 30 11 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_10_13 : Private.pairs.all (test U bs 30 11 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_10_14 : Private.pairs.all (test U bs 30 11 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_10_19 : Private.pairs.all (test U bs 30 11 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_10_21 : Private.pairs.all (test U bs 30 11 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_10_22 : Private.pairs.all (test U bs 30 11 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_10_25 : Private.pairs.all (test U bs 30 11 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_10_26 : Private.pairs.all (test U bs 30 11 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_10_28 : Private.pairs.all (test U bs 30 11 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_10_7,x30_11_10_11,x30_11_10_13,x30_11_10_14,x30_11_10_19,x30_11_10_21,x30_11_10_22,x30_11_10_25,x30_11_10_26,x30_11_10_28,Bool.true_and]
theorem x30_11_12_7 : Private.pairs.all (test U bs 30 11 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_12_11 : Private.pairs.all (test U bs 30 11 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_12_13 : Private.pairs.all (test U bs 30 11 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_12_14 : Private.pairs.all (test U bs 30 11 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_12_19 : Private.pairs.all (test U bs 30 11 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_12_21 : Private.pairs.all (test U bs 30 11 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_12_22 : Private.pairs.all (test U bs 30 11 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_12_25 : Private.pairs.all (test U bs 30 11 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_12_26 : Private.pairs.all (test U bs 30 11 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_12_28 : Private.pairs.all (test U bs 30 11 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_12_7,x30_11_12_11,x30_11_12_13,x30_11_12_14,x30_11_12_19,x30_11_12_21,x30_11_12_22,x30_11_12_25,x30_11_12_26,x30_11_12_28,Bool.true_and]
theorem x30_11_17_7 : Private.pairs.all (test U bs 30 11 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_17_11 : Private.pairs.all (test U bs 30 11 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_17_13 : Private.pairs.all (test U bs 30 11 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_17_14 : Private.pairs.all (test U bs 30 11 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_17_19 : Private.pairs.all (test U bs 30 11 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_17_21 : Private.pairs.all (test U bs 30 11 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_17_22 : Private.pairs.all (test U bs 30 11 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_17_25 : Private.pairs.all (test U bs 30 11 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_17_26 : Private.pairs.all (test U bs 30 11 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_17_28 : Private.pairs.all (test U bs 30 11 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_17_7,x30_11_17_11,x30_11_17_13,x30_11_17_14,x30_11_17_19,x30_11_17_21,x30_11_17_22,x30_11_17_25,x30_11_17_26,x30_11_17_28,Bool.true_and]
theorem x30_11_18_7 : Private.pairs.all (test U bs 30 11 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_18_11 : Private.pairs.all (test U bs 30 11 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_18_13 : Private.pairs.all (test U bs 30 11 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_18_14 : Private.pairs.all (test U bs 30 11 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_18_19 : Private.pairs.all (test U bs 30 11 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_18_21 : Private.pairs.all (test U bs 30 11 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_18_22 : Private.pairs.all (test U bs 30 11 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_18_25 : Private.pairs.all (test U bs 30 11 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_18_26 : Private.pairs.all (test U bs 30 11 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_18_28 : Private.pairs.all (test U bs 30 11 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_18_7,x30_11_18_11,x30_11_18_13,x30_11_18_14,x30_11_18_19,x30_11_18_21,x30_11_18_22,x30_11_18_25,x30_11_18_26,x30_11_18_28,Bool.true_and]
theorem x30_11_20_7 : Private.pairs.all (test U bs 30 11 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_20_11 : Private.pairs.all (test U bs 30 11 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_20_13 : Private.pairs.all (test U bs 30 11 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_20_14 : Private.pairs.all (test U bs 30 11 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_20_19 : Private.pairs.all (test U bs 30 11 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_20_21 : Private.pairs.all (test U bs 30 11 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_20_22 : Private.pairs.all (test U bs 30 11 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_20_25 : Private.pairs.all (test U bs 30 11 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_20_26 : Private.pairs.all (test U bs 30 11 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_20_28 : Private.pairs.all (test U bs 30 11 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_20_7,x30_11_20_11,x30_11_20_13,x30_11_20_14,x30_11_20_19,x30_11_20_21,x30_11_20_22,x30_11_20_25,x30_11_20_26,x30_11_20_28,Bool.true_and]
theorem x30_11_24_7 : Private.pairs.all (test U bs 30 11 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_11_24_11 : Private.pairs.all (test U bs 30 11 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_11_24_13 : Private.pairs.all (test U bs 30 11 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_11_24_14 : Private.pairs.all (test U bs 30 11 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_11_24_19 : Private.pairs.all (test U bs 30 11 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_11_24_21 : Private.pairs.all (test U bs 30 11 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_11_24_22 : Private.pairs.all (test U bs 30 11 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_11_24_25 : Private.pairs.all (test U bs 30 11 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_11_24_26 : Private.pairs.all (test U bs 30 11 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_11_24_28 : Private.pairs.all (test U bs 30 11 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_11_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 11 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 11 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_11_24_7,x30_11_24_11,x30_11_24_13,x30_11_24_14,x30_11_24_19,x30_11_24_21,x30_11_24_22,x30_11_24_25,x30_11_24_26,x30_11_24_28,Bool.true_and]
theorem z30_11 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 11 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 11 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_11_3,y30_11_5,y30_11_6,y30_11_9,y30_11_10,y30_11_12,y30_11_17,y30_11_18,y30_11_20,y30_11_24,Bool.true_and]
theorem x30_13_3_7 : Private.pairs.all (test U bs 30 13 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_3_11 : Private.pairs.all (test U bs 30 13 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_3_13 : Private.pairs.all (test U bs 30 13 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_3_14 : Private.pairs.all (test U bs 30 13 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_3_19 : Private.pairs.all (test U bs 30 13 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_3_21 : Private.pairs.all (test U bs 30 13 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_3_22 : Private.pairs.all (test U bs 30 13 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_3_25 : Private.pairs.all (test U bs 30 13 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_3_26 : Private.pairs.all (test U bs 30 13 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_3_28 : Private.pairs.all (test U bs 30 13 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_3_7,x30_13_3_11,x30_13_3_13,x30_13_3_14,x30_13_3_19,x30_13_3_21,x30_13_3_22,x30_13_3_25,x30_13_3_26,x30_13_3_28,Bool.true_and]
theorem x30_13_5_7 : Private.pairs.all (test U bs 30 13 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_5_11 : Private.pairs.all (test U bs 30 13 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_5_13 : Private.pairs.all (test U bs 30 13 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_5_14 : Private.pairs.all (test U bs 30 13 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_5_19 : Private.pairs.all (test U bs 30 13 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_5_21 : Private.pairs.all (test U bs 30 13 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_5_22 : Private.pairs.all (test U bs 30 13 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_5_25 : Private.pairs.all (test U bs 30 13 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_5_26 : Private.pairs.all (test U bs 30 13 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_5_28 : Private.pairs.all (test U bs 30 13 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_5_7,x30_13_5_11,x30_13_5_13,x30_13_5_14,x30_13_5_19,x30_13_5_21,x30_13_5_22,x30_13_5_25,x30_13_5_26,x30_13_5_28,Bool.true_and]
theorem x30_13_6_7 : Private.pairs.all (test U bs 30 13 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_6_11 : Private.pairs.all (test U bs 30 13 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_6_13 : Private.pairs.all (test U bs 30 13 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_6_14 : Private.pairs.all (test U bs 30 13 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_6_19 : Private.pairs.all (test U bs 30 13 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_6_21 : Private.pairs.all (test U bs 30 13 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_6_22 : Private.pairs.all (test U bs 30 13 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_6_25 : Private.pairs.all (test U bs 30 13 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_6_26 : Private.pairs.all (test U bs 30 13 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_6_28 : Private.pairs.all (test U bs 30 13 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_6_7,x30_13_6_11,x30_13_6_13,x30_13_6_14,x30_13_6_19,x30_13_6_21,x30_13_6_22,x30_13_6_25,x30_13_6_26,x30_13_6_28,Bool.true_and]
theorem x30_13_9_7 : Private.pairs.all (test U bs 30 13 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_9_11 : Private.pairs.all (test U bs 30 13 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_9_13 : Private.pairs.all (test U bs 30 13 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_9_14 : Private.pairs.all (test U bs 30 13 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_9_19 : Private.pairs.all (test U bs 30 13 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_9_21 : Private.pairs.all (test U bs 30 13 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_9_22 : Private.pairs.all (test U bs 30 13 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_9_25 : Private.pairs.all (test U bs 30 13 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_9_26 : Private.pairs.all (test U bs 30 13 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_9_28 : Private.pairs.all (test U bs 30 13 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_9_7,x30_13_9_11,x30_13_9_13,x30_13_9_14,x30_13_9_19,x30_13_9_21,x30_13_9_22,x30_13_9_25,x30_13_9_26,x30_13_9_28,Bool.true_and]
theorem x30_13_10_7 : Private.pairs.all (test U bs 30 13 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_10_11 : Private.pairs.all (test U bs 30 13 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_10_13 : Private.pairs.all (test U bs 30 13 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_10_14 : Private.pairs.all (test U bs 30 13 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_10_19 : Private.pairs.all (test U bs 30 13 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_10_21 : Private.pairs.all (test U bs 30 13 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_10_22 : Private.pairs.all (test U bs 30 13 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_10_25 : Private.pairs.all (test U bs 30 13 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_10_26 : Private.pairs.all (test U bs 30 13 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_10_28 : Private.pairs.all (test U bs 30 13 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_10_7,x30_13_10_11,x30_13_10_13,x30_13_10_14,x30_13_10_19,x30_13_10_21,x30_13_10_22,x30_13_10_25,x30_13_10_26,x30_13_10_28,Bool.true_and]
theorem x30_13_12_7 : Private.pairs.all (test U bs 30 13 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_12_11 : Private.pairs.all (test U bs 30 13 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_12_13 : Private.pairs.all (test U bs 30 13 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_12_14 : Private.pairs.all (test U bs 30 13 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_12_19 : Private.pairs.all (test U bs 30 13 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_12_21 : Private.pairs.all (test U bs 30 13 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_12_22 : Private.pairs.all (test U bs 30 13 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_12_25 : Private.pairs.all (test U bs 30 13 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_12_26 : Private.pairs.all (test U bs 30 13 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_12_28 : Private.pairs.all (test U bs 30 13 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_12_7,x30_13_12_11,x30_13_12_13,x30_13_12_14,x30_13_12_19,x30_13_12_21,x30_13_12_22,x30_13_12_25,x30_13_12_26,x30_13_12_28,Bool.true_and]
theorem x30_13_17_7 : Private.pairs.all (test U bs 30 13 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_17_11 : Private.pairs.all (test U bs 30 13 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_17_13 : Private.pairs.all (test U bs 30 13 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_17_14 : Private.pairs.all (test U bs 30 13 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_17_19 : Private.pairs.all (test U bs 30 13 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_17_21 : Private.pairs.all (test U bs 30 13 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_17_22 : Private.pairs.all (test U bs 30 13 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_17_25 : Private.pairs.all (test U bs 30 13 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_17_26 : Private.pairs.all (test U bs 30 13 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_17_28 : Private.pairs.all (test U bs 30 13 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_17_7,x30_13_17_11,x30_13_17_13,x30_13_17_14,x30_13_17_19,x30_13_17_21,x30_13_17_22,x30_13_17_25,x30_13_17_26,x30_13_17_28,Bool.true_and]
theorem x30_13_18_7 : Private.pairs.all (test U bs 30 13 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_18_11 : Private.pairs.all (test U bs 30 13 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_18_13 : Private.pairs.all (test U bs 30 13 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_18_14 : Private.pairs.all (test U bs 30 13 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_18_19 : Private.pairs.all (test U bs 30 13 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_18_21 : Private.pairs.all (test U bs 30 13 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_18_22 : Private.pairs.all (test U bs 30 13 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_18_25 : Private.pairs.all (test U bs 30 13 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_18_26 : Private.pairs.all (test U bs 30 13 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_18_28 : Private.pairs.all (test U bs 30 13 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_18_7,x30_13_18_11,x30_13_18_13,x30_13_18_14,x30_13_18_19,x30_13_18_21,x30_13_18_22,x30_13_18_25,x30_13_18_26,x30_13_18_28,Bool.true_and]
theorem x30_13_20_7 : Private.pairs.all (test U bs 30 13 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_20_11 : Private.pairs.all (test U bs 30 13 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_20_13 : Private.pairs.all (test U bs 30 13 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_20_14 : Private.pairs.all (test U bs 30 13 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_20_19 : Private.pairs.all (test U bs 30 13 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_20_21 : Private.pairs.all (test U bs 30 13 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_20_22 : Private.pairs.all (test U bs 30 13 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_20_25 : Private.pairs.all (test U bs 30 13 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_20_26 : Private.pairs.all (test U bs 30 13 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_20_28 : Private.pairs.all (test U bs 30 13 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_20_7,x30_13_20_11,x30_13_20_13,x30_13_20_14,x30_13_20_19,x30_13_20_21,x30_13_20_22,x30_13_20_25,x30_13_20_26,x30_13_20_28,Bool.true_and]
theorem x30_13_24_7 : Private.pairs.all (test U bs 30 13 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_13_24_11 : Private.pairs.all (test U bs 30 13 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_13_24_13 : Private.pairs.all (test U bs 30 13 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_13_24_14 : Private.pairs.all (test U bs 30 13 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_13_24_19 : Private.pairs.all (test U bs 30 13 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_13_24_21 : Private.pairs.all (test U bs 30 13 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_13_24_22 : Private.pairs.all (test U bs 30 13 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_13_24_25 : Private.pairs.all (test U bs 30 13 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_13_24_26 : Private.pairs.all (test U bs 30 13 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_13_24_28 : Private.pairs.all (test U bs 30 13 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_13_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 13 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 13 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_13_24_7,x30_13_24_11,x30_13_24_13,x30_13_24_14,x30_13_24_19,x30_13_24_21,x30_13_24_22,x30_13_24_25,x30_13_24_26,x30_13_24_28,Bool.true_and]
theorem z30_13 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 13 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 13 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_13_3,y30_13_5,y30_13_6,y30_13_9,y30_13_10,y30_13_12,y30_13_17,y30_13_18,y30_13_20,y30_13_24,Bool.true_and]
theorem x30_14_3_7 : Private.pairs.all (test U bs 30 14 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_3_11 : Private.pairs.all (test U bs 30 14 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_3_13 : Private.pairs.all (test U bs 30 14 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_3_14 : Private.pairs.all (test U bs 30 14 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_3_19 : Private.pairs.all (test U bs 30 14 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_3_21 : Private.pairs.all (test U bs 30 14 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_3_22 : Private.pairs.all (test U bs 30 14 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_3_25 : Private.pairs.all (test U bs 30 14 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_3_26 : Private.pairs.all (test U bs 30 14 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_3_28 : Private.pairs.all (test U bs 30 14 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_3_7,x30_14_3_11,x30_14_3_13,x30_14_3_14,x30_14_3_19,x30_14_3_21,x30_14_3_22,x30_14_3_25,x30_14_3_26,x30_14_3_28,Bool.true_and]
theorem x30_14_5_7 : Private.pairs.all (test U bs 30 14 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_5_11 : Private.pairs.all (test U bs 30 14 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_5_13 : Private.pairs.all (test U bs 30 14 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_5_14 : Private.pairs.all (test U bs 30 14 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_5_19 : Private.pairs.all (test U bs 30 14 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_5_21 : Private.pairs.all (test U bs 30 14 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_5_22 : Private.pairs.all (test U bs 30 14 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_5_25 : Private.pairs.all (test U bs 30 14 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_5_26 : Private.pairs.all (test U bs 30 14 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_5_28 : Private.pairs.all (test U bs 30 14 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_5_7,x30_14_5_11,x30_14_5_13,x30_14_5_14,x30_14_5_19,x30_14_5_21,x30_14_5_22,x30_14_5_25,x30_14_5_26,x30_14_5_28,Bool.true_and]
theorem x30_14_6_7 : Private.pairs.all (test U bs 30 14 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_6_11 : Private.pairs.all (test U bs 30 14 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_6_13 : Private.pairs.all (test U bs 30 14 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_6_14 : Private.pairs.all (test U bs 30 14 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_6_19 : Private.pairs.all (test U bs 30 14 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_6_21 : Private.pairs.all (test U bs 30 14 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_6_22 : Private.pairs.all (test U bs 30 14 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_6_25 : Private.pairs.all (test U bs 30 14 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_6_26 : Private.pairs.all (test U bs 30 14 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_6_28 : Private.pairs.all (test U bs 30 14 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_6_7,x30_14_6_11,x30_14_6_13,x30_14_6_14,x30_14_6_19,x30_14_6_21,x30_14_6_22,x30_14_6_25,x30_14_6_26,x30_14_6_28,Bool.true_and]
theorem x30_14_9_7 : Private.pairs.all (test U bs 30 14 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_9_11 : Private.pairs.all (test U bs 30 14 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_9_13 : Private.pairs.all (test U bs 30 14 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_9_14 : Private.pairs.all (test U bs 30 14 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_9_19 : Private.pairs.all (test U bs 30 14 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_9_21 : Private.pairs.all (test U bs 30 14 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_9_22 : Private.pairs.all (test U bs 30 14 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_9_25 : Private.pairs.all (test U bs 30 14 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_9_26 : Private.pairs.all (test U bs 30 14 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_9_28 : Private.pairs.all (test U bs 30 14 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_9_7,x30_14_9_11,x30_14_9_13,x30_14_9_14,x30_14_9_19,x30_14_9_21,x30_14_9_22,x30_14_9_25,x30_14_9_26,x30_14_9_28,Bool.true_and]
theorem x30_14_10_7 : Private.pairs.all (test U bs 30 14 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_10_11 : Private.pairs.all (test U bs 30 14 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_10_13 : Private.pairs.all (test U bs 30 14 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_10_14 : Private.pairs.all (test U bs 30 14 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_10_19 : Private.pairs.all (test U bs 30 14 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_10_21 : Private.pairs.all (test U bs 30 14 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_10_22 : Private.pairs.all (test U bs 30 14 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_10_25 : Private.pairs.all (test U bs 30 14 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_10_26 : Private.pairs.all (test U bs 30 14 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_10_28 : Private.pairs.all (test U bs 30 14 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_10_7,x30_14_10_11,x30_14_10_13,x30_14_10_14,x30_14_10_19,x30_14_10_21,x30_14_10_22,x30_14_10_25,x30_14_10_26,x30_14_10_28,Bool.true_and]
theorem x30_14_12_7 : Private.pairs.all (test U bs 30 14 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_12_11 : Private.pairs.all (test U bs 30 14 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_12_13 : Private.pairs.all (test U bs 30 14 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_12_14 : Private.pairs.all (test U bs 30 14 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_12_19 : Private.pairs.all (test U bs 30 14 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_12_21 : Private.pairs.all (test U bs 30 14 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_12_22 : Private.pairs.all (test U bs 30 14 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_12_25 : Private.pairs.all (test U bs 30 14 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_12_26 : Private.pairs.all (test U bs 30 14 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_12_28 : Private.pairs.all (test U bs 30 14 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_12_7,x30_14_12_11,x30_14_12_13,x30_14_12_14,x30_14_12_19,x30_14_12_21,x30_14_12_22,x30_14_12_25,x30_14_12_26,x30_14_12_28,Bool.true_and]
theorem x30_14_17_7 : Private.pairs.all (test U bs 30 14 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_17_11 : Private.pairs.all (test U bs 30 14 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_17_13 : Private.pairs.all (test U bs 30 14 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_17_14 : Private.pairs.all (test U bs 30 14 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_17_19 : Private.pairs.all (test U bs 30 14 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_17_21 : Private.pairs.all (test U bs 30 14 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_17_22 : Private.pairs.all (test U bs 30 14 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_17_25 : Private.pairs.all (test U bs 30 14 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_17_26 : Private.pairs.all (test U bs 30 14 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_17_28 : Private.pairs.all (test U bs 30 14 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_17_7,x30_14_17_11,x30_14_17_13,x30_14_17_14,x30_14_17_19,x30_14_17_21,x30_14_17_22,x30_14_17_25,x30_14_17_26,x30_14_17_28,Bool.true_and]
theorem x30_14_18_7 : Private.pairs.all (test U bs 30 14 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_18_11 : Private.pairs.all (test U bs 30 14 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_18_13 : Private.pairs.all (test U bs 30 14 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_18_14 : Private.pairs.all (test U bs 30 14 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_18_19 : Private.pairs.all (test U bs 30 14 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_18_21 : Private.pairs.all (test U bs 30 14 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_18_22 : Private.pairs.all (test U bs 30 14 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_18_25 : Private.pairs.all (test U bs 30 14 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_18_26 : Private.pairs.all (test U bs 30 14 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_18_28 : Private.pairs.all (test U bs 30 14 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_18_7,x30_14_18_11,x30_14_18_13,x30_14_18_14,x30_14_18_19,x30_14_18_21,x30_14_18_22,x30_14_18_25,x30_14_18_26,x30_14_18_28,Bool.true_and]
theorem x30_14_20_7 : Private.pairs.all (test U bs 30 14 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_20_11 : Private.pairs.all (test U bs 30 14 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_20_13 : Private.pairs.all (test U bs 30 14 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_20_14 : Private.pairs.all (test U bs 30 14 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_20_19 : Private.pairs.all (test U bs 30 14 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_20_21 : Private.pairs.all (test U bs 30 14 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_20_22 : Private.pairs.all (test U bs 30 14 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_20_25 : Private.pairs.all (test U bs 30 14 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_20_26 : Private.pairs.all (test U bs 30 14 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_20_28 : Private.pairs.all (test U bs 30 14 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_20_7,x30_14_20_11,x30_14_20_13,x30_14_20_14,x30_14_20_19,x30_14_20_21,x30_14_20_22,x30_14_20_25,x30_14_20_26,x30_14_20_28,Bool.true_and]
theorem x30_14_24_7 : Private.pairs.all (test U bs 30 14 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_14_24_11 : Private.pairs.all (test U bs 30 14 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_14_24_13 : Private.pairs.all (test U bs 30 14 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_14_24_14 : Private.pairs.all (test U bs 30 14 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_14_24_19 : Private.pairs.all (test U bs 30 14 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_14_24_21 : Private.pairs.all (test U bs 30 14 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_14_24_22 : Private.pairs.all (test U bs 30 14 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_14_24_25 : Private.pairs.all (test U bs 30 14 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_14_24_26 : Private.pairs.all (test U bs 30 14 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_14_24_28 : Private.pairs.all (test U bs 30 14 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_14_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 14 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 14 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_14_24_7,x30_14_24_11,x30_14_24_13,x30_14_24_14,x30_14_24_19,x30_14_24_21,x30_14_24_22,x30_14_24_25,x30_14_24_26,x30_14_24_28,Bool.true_and]
theorem z30_14 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 14 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 14 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_14_3,y30_14_5,y30_14_6,y30_14_9,y30_14_10,y30_14_12,y30_14_17,y30_14_18,y30_14_20,y30_14_24,Bool.true_and]
theorem x30_19_3_7 : Private.pairs.all (test U bs 30 19 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_3_11 : Private.pairs.all (test U bs 30 19 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_3_13 : Private.pairs.all (test U bs 30 19 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_3_14 : Private.pairs.all (test U bs 30 19 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_3_19 : Private.pairs.all (test U bs 30 19 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_3_21 : Private.pairs.all (test U bs 30 19 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_3_22 : Private.pairs.all (test U bs 30 19 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_3_25 : Private.pairs.all (test U bs 30 19 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_3_26 : Private.pairs.all (test U bs 30 19 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_3_28 : Private.pairs.all (test U bs 30 19 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_3_7,x30_19_3_11,x30_19_3_13,x30_19_3_14,x30_19_3_19,x30_19_3_21,x30_19_3_22,x30_19_3_25,x30_19_3_26,x30_19_3_28,Bool.true_and]
theorem x30_19_5_7 : Private.pairs.all (test U bs 30 19 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_5_11 : Private.pairs.all (test U bs 30 19 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_5_13 : Private.pairs.all (test U bs 30 19 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_5_14 : Private.pairs.all (test U bs 30 19 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_5_19 : Private.pairs.all (test U bs 30 19 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_5_21 : Private.pairs.all (test U bs 30 19 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_5_22 : Private.pairs.all (test U bs 30 19 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_5_25 : Private.pairs.all (test U bs 30 19 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_5_26 : Private.pairs.all (test U bs 30 19 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_5_28 : Private.pairs.all (test U bs 30 19 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_5_7,x30_19_5_11,x30_19_5_13,x30_19_5_14,x30_19_5_19,x30_19_5_21,x30_19_5_22,x30_19_5_25,x30_19_5_26,x30_19_5_28,Bool.true_and]
theorem x30_19_6_7 : Private.pairs.all (test U bs 30 19 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_6_11 : Private.pairs.all (test U bs 30 19 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_6_13 : Private.pairs.all (test U bs 30 19 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_6_14 : Private.pairs.all (test U bs 30 19 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_6_19 : Private.pairs.all (test U bs 30 19 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_6_21 : Private.pairs.all (test U bs 30 19 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_6_22 : Private.pairs.all (test U bs 30 19 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_6_25 : Private.pairs.all (test U bs 30 19 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_6_26 : Private.pairs.all (test U bs 30 19 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_6_28 : Private.pairs.all (test U bs 30 19 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_6_7,x30_19_6_11,x30_19_6_13,x30_19_6_14,x30_19_6_19,x30_19_6_21,x30_19_6_22,x30_19_6_25,x30_19_6_26,x30_19_6_28,Bool.true_and]
theorem x30_19_9_7 : Private.pairs.all (test U bs 30 19 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_9_11 : Private.pairs.all (test U bs 30 19 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_9_13 : Private.pairs.all (test U bs 30 19 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_9_14 : Private.pairs.all (test U bs 30 19 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_9_19 : Private.pairs.all (test U bs 30 19 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_9_21 : Private.pairs.all (test U bs 30 19 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_9_22 : Private.pairs.all (test U bs 30 19 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_9_25 : Private.pairs.all (test U bs 30 19 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_9_26 : Private.pairs.all (test U bs 30 19 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_9_28 : Private.pairs.all (test U bs 30 19 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_9_7,x30_19_9_11,x30_19_9_13,x30_19_9_14,x30_19_9_19,x30_19_9_21,x30_19_9_22,x30_19_9_25,x30_19_9_26,x30_19_9_28,Bool.true_and]
theorem x30_19_10_7 : Private.pairs.all (test U bs 30 19 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_10_11 : Private.pairs.all (test U bs 30 19 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_10_13 : Private.pairs.all (test U bs 30 19 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_10_14 : Private.pairs.all (test U bs 30 19 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_10_19 : Private.pairs.all (test U bs 30 19 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_10_21 : Private.pairs.all (test U bs 30 19 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_10_22 : Private.pairs.all (test U bs 30 19 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_10_25 : Private.pairs.all (test U bs 30 19 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_10_26 : Private.pairs.all (test U bs 30 19 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_10_28 : Private.pairs.all (test U bs 30 19 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_10_7,x30_19_10_11,x30_19_10_13,x30_19_10_14,x30_19_10_19,x30_19_10_21,x30_19_10_22,x30_19_10_25,x30_19_10_26,x30_19_10_28,Bool.true_and]
theorem x30_19_12_7 : Private.pairs.all (test U bs 30 19 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_12_11 : Private.pairs.all (test U bs 30 19 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_12_13 : Private.pairs.all (test U bs 30 19 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_12_14 : Private.pairs.all (test U bs 30 19 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_12_19 : Private.pairs.all (test U bs 30 19 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_12_21 : Private.pairs.all (test U bs 30 19 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_12_22 : Private.pairs.all (test U bs 30 19 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_12_25 : Private.pairs.all (test U bs 30 19 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_12_26 : Private.pairs.all (test U bs 30 19 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_12_28 : Private.pairs.all (test U bs 30 19 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_12_7,x30_19_12_11,x30_19_12_13,x30_19_12_14,x30_19_12_19,x30_19_12_21,x30_19_12_22,x30_19_12_25,x30_19_12_26,x30_19_12_28,Bool.true_and]
theorem x30_19_17_7 : Private.pairs.all (test U bs 30 19 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_17_11 : Private.pairs.all (test U bs 30 19 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_17_13 : Private.pairs.all (test U bs 30 19 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_17_14 : Private.pairs.all (test U bs 30 19 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_17_19 : Private.pairs.all (test U bs 30 19 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_17_21 : Private.pairs.all (test U bs 30 19 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_17_22 : Private.pairs.all (test U bs 30 19 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_17_25 : Private.pairs.all (test U bs 30 19 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_17_26 : Private.pairs.all (test U bs 30 19 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_17_28 : Private.pairs.all (test U bs 30 19 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_17_7,x30_19_17_11,x30_19_17_13,x30_19_17_14,x30_19_17_19,x30_19_17_21,x30_19_17_22,x30_19_17_25,x30_19_17_26,x30_19_17_28,Bool.true_and]
theorem x30_19_18_7 : Private.pairs.all (test U bs 30 19 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_18_11 : Private.pairs.all (test U bs 30 19 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_18_13 : Private.pairs.all (test U bs 30 19 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_18_14 : Private.pairs.all (test U bs 30 19 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_18_19 : Private.pairs.all (test U bs 30 19 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_18_21 : Private.pairs.all (test U bs 30 19 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_18_22 : Private.pairs.all (test U bs 30 19 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_18_25 : Private.pairs.all (test U bs 30 19 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_18_26 : Private.pairs.all (test U bs 30 19 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_18_28 : Private.pairs.all (test U bs 30 19 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_18_7,x30_19_18_11,x30_19_18_13,x30_19_18_14,x30_19_18_19,x30_19_18_21,x30_19_18_22,x30_19_18_25,x30_19_18_26,x30_19_18_28,Bool.true_and]
theorem x30_19_20_7 : Private.pairs.all (test U bs 30 19 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_20_11 : Private.pairs.all (test U bs 30 19 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_20_13 : Private.pairs.all (test U bs 30 19 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_20_14 : Private.pairs.all (test U bs 30 19 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_20_19 : Private.pairs.all (test U bs 30 19 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_20_21 : Private.pairs.all (test U bs 30 19 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_20_22 : Private.pairs.all (test U bs 30 19 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_20_25 : Private.pairs.all (test U bs 30 19 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_20_26 : Private.pairs.all (test U bs 30 19 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_20_28 : Private.pairs.all (test U bs 30 19 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_20_7,x30_19_20_11,x30_19_20_13,x30_19_20_14,x30_19_20_19,x30_19_20_21,x30_19_20_22,x30_19_20_25,x30_19_20_26,x30_19_20_28,Bool.true_and]
theorem x30_19_24_7 : Private.pairs.all (test U bs 30 19 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_19_24_11 : Private.pairs.all (test U bs 30 19 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_19_24_13 : Private.pairs.all (test U bs 30 19 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_19_24_14 : Private.pairs.all (test U bs 30 19 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_19_24_19 : Private.pairs.all (test U bs 30 19 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_19_24_21 : Private.pairs.all (test U bs 30 19 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_19_24_22 : Private.pairs.all (test U bs 30 19 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_19_24_25 : Private.pairs.all (test U bs 30 19 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_19_24_26 : Private.pairs.all (test U bs 30 19 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_19_24_28 : Private.pairs.all (test U bs 30 19 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_19_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 19 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 19 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_19_24_7,x30_19_24_11,x30_19_24_13,x30_19_24_14,x30_19_24_19,x30_19_24_21,x30_19_24_22,x30_19_24_25,x30_19_24_26,x30_19_24_28,Bool.true_and]
theorem z30_19 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 19 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 19 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_19_3,y30_19_5,y30_19_6,y30_19_9,y30_19_10,y30_19_12,y30_19_17,y30_19_18,y30_19_20,y30_19_24,Bool.true_and]
theorem x30_21_3_7 : Private.pairs.all (test U bs 30 21 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_3_11 : Private.pairs.all (test U bs 30 21 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_3_13 : Private.pairs.all (test U bs 30 21 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_3_14 : Private.pairs.all (test U bs 30 21 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_3_19 : Private.pairs.all (test U bs 30 21 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_3_21 : Private.pairs.all (test U bs 30 21 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_3_22 : Private.pairs.all (test U bs 30 21 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_3_25 : Private.pairs.all (test U bs 30 21 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_3_26 : Private.pairs.all (test U bs 30 21 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_3_28 : Private.pairs.all (test U bs 30 21 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_3_7,x30_21_3_11,x30_21_3_13,x30_21_3_14,x30_21_3_19,x30_21_3_21,x30_21_3_22,x30_21_3_25,x30_21_3_26,x30_21_3_28,Bool.true_and]
theorem x30_21_5_7 : Private.pairs.all (test U bs 30 21 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_5_11 : Private.pairs.all (test U bs 30 21 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_5_13 : Private.pairs.all (test U bs 30 21 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_5_14 : Private.pairs.all (test U bs 30 21 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_5_19 : Private.pairs.all (test U bs 30 21 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_5_21 : Private.pairs.all (test U bs 30 21 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_5_22 : Private.pairs.all (test U bs 30 21 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_5_25 : Private.pairs.all (test U bs 30 21 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_5_26 : Private.pairs.all (test U bs 30 21 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_5_28 : Private.pairs.all (test U bs 30 21 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_5_7,x30_21_5_11,x30_21_5_13,x30_21_5_14,x30_21_5_19,x30_21_5_21,x30_21_5_22,x30_21_5_25,x30_21_5_26,x30_21_5_28,Bool.true_and]
theorem x30_21_6_7 : Private.pairs.all (test U bs 30 21 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_6_11 : Private.pairs.all (test U bs 30 21 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_6_13 : Private.pairs.all (test U bs 30 21 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_6_14 : Private.pairs.all (test U bs 30 21 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_6_19 : Private.pairs.all (test U bs 30 21 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_6_21 : Private.pairs.all (test U bs 30 21 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_6_22 : Private.pairs.all (test U bs 30 21 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_6_25 : Private.pairs.all (test U bs 30 21 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_6_26 : Private.pairs.all (test U bs 30 21 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_6_28 : Private.pairs.all (test U bs 30 21 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_6_7,x30_21_6_11,x30_21_6_13,x30_21_6_14,x30_21_6_19,x30_21_6_21,x30_21_6_22,x30_21_6_25,x30_21_6_26,x30_21_6_28,Bool.true_and]
theorem x30_21_9_7 : Private.pairs.all (test U bs 30 21 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_9_11 : Private.pairs.all (test U bs 30 21 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_9_13 : Private.pairs.all (test U bs 30 21 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_9_14 : Private.pairs.all (test U bs 30 21 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_9_19 : Private.pairs.all (test U bs 30 21 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_9_21 : Private.pairs.all (test U bs 30 21 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_9_22 : Private.pairs.all (test U bs 30 21 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_9_25 : Private.pairs.all (test U bs 30 21 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_9_26 : Private.pairs.all (test U bs 30 21 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_9_28 : Private.pairs.all (test U bs 30 21 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_9_7,x30_21_9_11,x30_21_9_13,x30_21_9_14,x30_21_9_19,x30_21_9_21,x30_21_9_22,x30_21_9_25,x30_21_9_26,x30_21_9_28,Bool.true_and]
theorem x30_21_10_7 : Private.pairs.all (test U bs 30 21 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_10_11 : Private.pairs.all (test U bs 30 21 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_10_13 : Private.pairs.all (test U bs 30 21 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_10_14 : Private.pairs.all (test U bs 30 21 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_10_19 : Private.pairs.all (test U bs 30 21 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_10_21 : Private.pairs.all (test U bs 30 21 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_10_22 : Private.pairs.all (test U bs 30 21 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_10_25 : Private.pairs.all (test U bs 30 21 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_10_26 : Private.pairs.all (test U bs 30 21 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_10_28 : Private.pairs.all (test U bs 30 21 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_10_7,x30_21_10_11,x30_21_10_13,x30_21_10_14,x30_21_10_19,x30_21_10_21,x30_21_10_22,x30_21_10_25,x30_21_10_26,x30_21_10_28,Bool.true_and]
theorem x30_21_12_7 : Private.pairs.all (test U bs 30 21 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_12_11 : Private.pairs.all (test U bs 30 21 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_12_13 : Private.pairs.all (test U bs 30 21 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_12_14 : Private.pairs.all (test U bs 30 21 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_12_19 : Private.pairs.all (test U bs 30 21 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_12_21 : Private.pairs.all (test U bs 30 21 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_12_22 : Private.pairs.all (test U bs 30 21 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_12_25 : Private.pairs.all (test U bs 30 21 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_12_26 : Private.pairs.all (test U bs 30 21 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_12_28 : Private.pairs.all (test U bs 30 21 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_12_7,x30_21_12_11,x30_21_12_13,x30_21_12_14,x30_21_12_19,x30_21_12_21,x30_21_12_22,x30_21_12_25,x30_21_12_26,x30_21_12_28,Bool.true_and]
theorem x30_21_17_7 : Private.pairs.all (test U bs 30 21 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_17_11 : Private.pairs.all (test U bs 30 21 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_17_13 : Private.pairs.all (test U bs 30 21 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_17_14 : Private.pairs.all (test U bs 30 21 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_17_19 : Private.pairs.all (test U bs 30 21 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_17_21 : Private.pairs.all (test U bs 30 21 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_17_22 : Private.pairs.all (test U bs 30 21 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_17_25 : Private.pairs.all (test U bs 30 21 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_17_26 : Private.pairs.all (test U bs 30 21 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_17_28 : Private.pairs.all (test U bs 30 21 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_17_7,x30_21_17_11,x30_21_17_13,x30_21_17_14,x30_21_17_19,x30_21_17_21,x30_21_17_22,x30_21_17_25,x30_21_17_26,x30_21_17_28,Bool.true_and]
theorem x30_21_18_7 : Private.pairs.all (test U bs 30 21 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_18_11 : Private.pairs.all (test U bs 30 21 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_18_13 : Private.pairs.all (test U bs 30 21 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_18_14 : Private.pairs.all (test U bs 30 21 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_18_19 : Private.pairs.all (test U bs 30 21 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_18_21 : Private.pairs.all (test U bs 30 21 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_18_22 : Private.pairs.all (test U bs 30 21 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_18_25 : Private.pairs.all (test U bs 30 21 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_18_26 : Private.pairs.all (test U bs 30 21 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_18_28 : Private.pairs.all (test U bs 30 21 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_18_7,x30_21_18_11,x30_21_18_13,x30_21_18_14,x30_21_18_19,x30_21_18_21,x30_21_18_22,x30_21_18_25,x30_21_18_26,x30_21_18_28,Bool.true_and]
theorem x30_21_20_7 : Private.pairs.all (test U bs 30 21 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_20_11 : Private.pairs.all (test U bs 30 21 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_20_13 : Private.pairs.all (test U bs 30 21 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_20_14 : Private.pairs.all (test U bs 30 21 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_20_19 : Private.pairs.all (test U bs 30 21 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_20_21 : Private.pairs.all (test U bs 30 21 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_20_22 : Private.pairs.all (test U bs 30 21 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_20_25 : Private.pairs.all (test U bs 30 21 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_20_26 : Private.pairs.all (test U bs 30 21 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_20_28 : Private.pairs.all (test U bs 30 21 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_20_7,x30_21_20_11,x30_21_20_13,x30_21_20_14,x30_21_20_19,x30_21_20_21,x30_21_20_22,x30_21_20_25,x30_21_20_26,x30_21_20_28,Bool.true_and]
theorem x30_21_24_7 : Private.pairs.all (test U bs 30 21 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_21_24_11 : Private.pairs.all (test U bs 30 21 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_21_24_13 : Private.pairs.all (test U bs 30 21 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_21_24_14 : Private.pairs.all (test U bs 30 21 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_21_24_19 : Private.pairs.all (test U bs 30 21 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_21_24_21 : Private.pairs.all (test U bs 30 21 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_21_24_22 : Private.pairs.all (test U bs 30 21 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_21_24_25 : Private.pairs.all (test U bs 30 21 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_21_24_26 : Private.pairs.all (test U bs 30 21 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_21_24_28 : Private.pairs.all (test U bs 30 21 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_21_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 21 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 21 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_21_24_7,x30_21_24_11,x30_21_24_13,x30_21_24_14,x30_21_24_19,x30_21_24_21,x30_21_24_22,x30_21_24_25,x30_21_24_26,x30_21_24_28,Bool.true_and]
theorem z30_21 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 21 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 21 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_21_3,y30_21_5,y30_21_6,y30_21_9,y30_21_10,y30_21_12,y30_21_17,y30_21_18,y30_21_20,y30_21_24,Bool.true_and]
theorem x30_22_3_7 : Private.pairs.all (test U bs 30 22 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_3_11 : Private.pairs.all (test U bs 30 22 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_3_13 : Private.pairs.all (test U bs 30 22 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_3_14 : Private.pairs.all (test U bs 30 22 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_3_19 : Private.pairs.all (test U bs 30 22 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_3_21 : Private.pairs.all (test U bs 30 22 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_3_22 : Private.pairs.all (test U bs 30 22 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_3_25 : Private.pairs.all (test U bs 30 22 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_3_26 : Private.pairs.all (test U bs 30 22 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_3_28 : Private.pairs.all (test U bs 30 22 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_3_7,x30_22_3_11,x30_22_3_13,x30_22_3_14,x30_22_3_19,x30_22_3_21,x30_22_3_22,x30_22_3_25,x30_22_3_26,x30_22_3_28,Bool.true_and]
theorem x30_22_5_7 : Private.pairs.all (test U bs 30 22 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_5_11 : Private.pairs.all (test U bs 30 22 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_5_13 : Private.pairs.all (test U bs 30 22 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_5_14 : Private.pairs.all (test U bs 30 22 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_5_19 : Private.pairs.all (test U bs 30 22 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_5_21 : Private.pairs.all (test U bs 30 22 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_5_22 : Private.pairs.all (test U bs 30 22 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_5_25 : Private.pairs.all (test U bs 30 22 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_5_26 : Private.pairs.all (test U bs 30 22 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_5_28 : Private.pairs.all (test U bs 30 22 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_5_7,x30_22_5_11,x30_22_5_13,x30_22_5_14,x30_22_5_19,x30_22_5_21,x30_22_5_22,x30_22_5_25,x30_22_5_26,x30_22_5_28,Bool.true_and]
theorem x30_22_6_7 : Private.pairs.all (test U bs 30 22 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_6_11 : Private.pairs.all (test U bs 30 22 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_6_13 : Private.pairs.all (test U bs 30 22 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_6_14 : Private.pairs.all (test U bs 30 22 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_6_19 : Private.pairs.all (test U bs 30 22 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_6_21 : Private.pairs.all (test U bs 30 22 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_6_22 : Private.pairs.all (test U bs 30 22 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_6_25 : Private.pairs.all (test U bs 30 22 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_6_26 : Private.pairs.all (test U bs 30 22 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_6_28 : Private.pairs.all (test U bs 30 22 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_6_7,x30_22_6_11,x30_22_6_13,x30_22_6_14,x30_22_6_19,x30_22_6_21,x30_22_6_22,x30_22_6_25,x30_22_6_26,x30_22_6_28,Bool.true_and]
theorem x30_22_9_7 : Private.pairs.all (test U bs 30 22 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_9_11 : Private.pairs.all (test U bs 30 22 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_9_13 : Private.pairs.all (test U bs 30 22 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_9_14 : Private.pairs.all (test U bs 30 22 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_9_19 : Private.pairs.all (test U bs 30 22 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_9_21 : Private.pairs.all (test U bs 30 22 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_9_22 : Private.pairs.all (test U bs 30 22 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_9_25 : Private.pairs.all (test U bs 30 22 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_9_26 : Private.pairs.all (test U bs 30 22 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_9_28 : Private.pairs.all (test U bs 30 22 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_9_7,x30_22_9_11,x30_22_9_13,x30_22_9_14,x30_22_9_19,x30_22_9_21,x30_22_9_22,x30_22_9_25,x30_22_9_26,x30_22_9_28,Bool.true_and]
theorem x30_22_10_7 : Private.pairs.all (test U bs 30 22 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_10_11 : Private.pairs.all (test U bs 30 22 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_10_13 : Private.pairs.all (test U bs 30 22 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_10_14 : Private.pairs.all (test U bs 30 22 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_10_19 : Private.pairs.all (test U bs 30 22 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_10_21 : Private.pairs.all (test U bs 30 22 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_10_22 : Private.pairs.all (test U bs 30 22 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_10_25 : Private.pairs.all (test U bs 30 22 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_10_26 : Private.pairs.all (test U bs 30 22 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_10_28 : Private.pairs.all (test U bs 30 22 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_10_7,x30_22_10_11,x30_22_10_13,x30_22_10_14,x30_22_10_19,x30_22_10_21,x30_22_10_22,x30_22_10_25,x30_22_10_26,x30_22_10_28,Bool.true_and]
theorem x30_22_12_7 : Private.pairs.all (test U bs 30 22 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_12_11 : Private.pairs.all (test U bs 30 22 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_12_13 : Private.pairs.all (test U bs 30 22 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_12_14 : Private.pairs.all (test U bs 30 22 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_12_19 : Private.pairs.all (test U bs 30 22 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_12_21 : Private.pairs.all (test U bs 30 22 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_12_22 : Private.pairs.all (test U bs 30 22 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_12_25 : Private.pairs.all (test U bs 30 22 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_12_26 : Private.pairs.all (test U bs 30 22 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_12_28 : Private.pairs.all (test U bs 30 22 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_12_7,x30_22_12_11,x30_22_12_13,x30_22_12_14,x30_22_12_19,x30_22_12_21,x30_22_12_22,x30_22_12_25,x30_22_12_26,x30_22_12_28,Bool.true_and]
theorem x30_22_17_7 : Private.pairs.all (test U bs 30 22 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_17_11 : Private.pairs.all (test U bs 30 22 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_17_13 : Private.pairs.all (test U bs 30 22 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_17_14 : Private.pairs.all (test U bs 30 22 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_17_19 : Private.pairs.all (test U bs 30 22 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_17_21 : Private.pairs.all (test U bs 30 22 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_17_22 : Private.pairs.all (test U bs 30 22 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_17_25 : Private.pairs.all (test U bs 30 22 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_17_26 : Private.pairs.all (test U bs 30 22 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_17_28 : Private.pairs.all (test U bs 30 22 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_17_7,x30_22_17_11,x30_22_17_13,x30_22_17_14,x30_22_17_19,x30_22_17_21,x30_22_17_22,x30_22_17_25,x30_22_17_26,x30_22_17_28,Bool.true_and]
theorem x30_22_18_7 : Private.pairs.all (test U bs 30 22 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_18_11 : Private.pairs.all (test U bs 30 22 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_18_13 : Private.pairs.all (test U bs 30 22 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_18_14 : Private.pairs.all (test U bs 30 22 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_18_19 : Private.pairs.all (test U bs 30 22 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_18_21 : Private.pairs.all (test U bs 30 22 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_18_22 : Private.pairs.all (test U bs 30 22 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_18_25 : Private.pairs.all (test U bs 30 22 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_18_26 : Private.pairs.all (test U bs 30 22 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_18_28 : Private.pairs.all (test U bs 30 22 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_18_7,x30_22_18_11,x30_22_18_13,x30_22_18_14,x30_22_18_19,x30_22_18_21,x30_22_18_22,x30_22_18_25,x30_22_18_26,x30_22_18_28,Bool.true_and]
theorem x30_22_20_7 : Private.pairs.all (test U bs 30 22 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_20_11 : Private.pairs.all (test U bs 30 22 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_20_13 : Private.pairs.all (test U bs 30 22 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_20_14 : Private.pairs.all (test U bs 30 22 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_20_19 : Private.pairs.all (test U bs 30 22 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_20_21 : Private.pairs.all (test U bs 30 22 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_20_22 : Private.pairs.all (test U bs 30 22 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_20_25 : Private.pairs.all (test U bs 30 22 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_20_26 : Private.pairs.all (test U bs 30 22 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_20_28 : Private.pairs.all (test U bs 30 22 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_20_7,x30_22_20_11,x30_22_20_13,x30_22_20_14,x30_22_20_19,x30_22_20_21,x30_22_20_22,x30_22_20_25,x30_22_20_26,x30_22_20_28,Bool.true_and]
theorem x30_22_24_7 : Private.pairs.all (test U bs 30 22 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_22_24_11 : Private.pairs.all (test U bs 30 22 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_22_24_13 : Private.pairs.all (test U bs 30 22 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_22_24_14 : Private.pairs.all (test U bs 30 22 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_22_24_19 : Private.pairs.all (test U bs 30 22 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_22_24_21 : Private.pairs.all (test U bs 30 22 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_22_24_22 : Private.pairs.all (test U bs 30 22 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_22_24_25 : Private.pairs.all (test U bs 30 22 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_22_24_26 : Private.pairs.all (test U bs 30 22 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_22_24_28 : Private.pairs.all (test U bs 30 22 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_22_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 22 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 22 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_22_24_7,x30_22_24_11,x30_22_24_13,x30_22_24_14,x30_22_24_19,x30_22_24_21,x30_22_24_22,x30_22_24_25,x30_22_24_26,x30_22_24_28,Bool.true_and]
theorem z30_22 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 22 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 22 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_22_3,y30_22_5,y30_22_6,y30_22_9,y30_22_10,y30_22_12,y30_22_17,y30_22_18,y30_22_20,y30_22_24,Bool.true_and]
theorem x30_25_3_7 : Private.pairs.all (test U bs 30 25 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_3_11 : Private.pairs.all (test U bs 30 25 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_3_13 : Private.pairs.all (test U bs 30 25 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_3_14 : Private.pairs.all (test U bs 30 25 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_3_19 : Private.pairs.all (test U bs 30 25 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_3_21 : Private.pairs.all (test U bs 30 25 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_3_22 : Private.pairs.all (test U bs 30 25 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_3_25 : Private.pairs.all (test U bs 30 25 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_3_26 : Private.pairs.all (test U bs 30 25 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_3_28 : Private.pairs.all (test U bs 30 25 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_3_7,x30_25_3_11,x30_25_3_13,x30_25_3_14,x30_25_3_19,x30_25_3_21,x30_25_3_22,x30_25_3_25,x30_25_3_26,x30_25_3_28,Bool.true_and]
theorem x30_25_5_7 : Private.pairs.all (test U bs 30 25 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_5_11 : Private.pairs.all (test U bs 30 25 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_5_13 : Private.pairs.all (test U bs 30 25 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_5_14 : Private.pairs.all (test U bs 30 25 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_5_19 : Private.pairs.all (test U bs 30 25 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_5_21 : Private.pairs.all (test U bs 30 25 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_5_22 : Private.pairs.all (test U bs 30 25 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_5_25 : Private.pairs.all (test U bs 30 25 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_5_26 : Private.pairs.all (test U bs 30 25 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_5_28 : Private.pairs.all (test U bs 30 25 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_5_7,x30_25_5_11,x30_25_5_13,x30_25_5_14,x30_25_5_19,x30_25_5_21,x30_25_5_22,x30_25_5_25,x30_25_5_26,x30_25_5_28,Bool.true_and]
theorem x30_25_6_7 : Private.pairs.all (test U bs 30 25 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_6_11 : Private.pairs.all (test U bs 30 25 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_6_13 : Private.pairs.all (test U bs 30 25 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_6_14 : Private.pairs.all (test U bs 30 25 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_6_19 : Private.pairs.all (test U bs 30 25 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_6_21 : Private.pairs.all (test U bs 30 25 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_6_22 : Private.pairs.all (test U bs 30 25 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_6_25 : Private.pairs.all (test U bs 30 25 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_6_26 : Private.pairs.all (test U bs 30 25 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_6_28 : Private.pairs.all (test U bs 30 25 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_6_7,x30_25_6_11,x30_25_6_13,x30_25_6_14,x30_25_6_19,x30_25_6_21,x30_25_6_22,x30_25_6_25,x30_25_6_26,x30_25_6_28,Bool.true_and]
theorem x30_25_9_7 : Private.pairs.all (test U bs 30 25 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_9_11 : Private.pairs.all (test U bs 30 25 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_9_13 : Private.pairs.all (test U bs 30 25 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_9_14 : Private.pairs.all (test U bs 30 25 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_9_19 : Private.pairs.all (test U bs 30 25 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_9_21 : Private.pairs.all (test U bs 30 25 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_9_22 : Private.pairs.all (test U bs 30 25 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_9_25 : Private.pairs.all (test U bs 30 25 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_9_26 : Private.pairs.all (test U bs 30 25 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_9_28 : Private.pairs.all (test U bs 30 25 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_9_7,x30_25_9_11,x30_25_9_13,x30_25_9_14,x30_25_9_19,x30_25_9_21,x30_25_9_22,x30_25_9_25,x30_25_9_26,x30_25_9_28,Bool.true_and]
theorem x30_25_10_7 : Private.pairs.all (test U bs 30 25 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_10_11 : Private.pairs.all (test U bs 30 25 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_10_13 : Private.pairs.all (test U bs 30 25 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_10_14 : Private.pairs.all (test U bs 30 25 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_10_19 : Private.pairs.all (test U bs 30 25 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_10_21 : Private.pairs.all (test U bs 30 25 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_10_22 : Private.pairs.all (test U bs 30 25 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_10_25 : Private.pairs.all (test U bs 30 25 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_10_26 : Private.pairs.all (test U bs 30 25 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_10_28 : Private.pairs.all (test U bs 30 25 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_10_7,x30_25_10_11,x30_25_10_13,x30_25_10_14,x30_25_10_19,x30_25_10_21,x30_25_10_22,x30_25_10_25,x30_25_10_26,x30_25_10_28,Bool.true_and]
theorem x30_25_12_7 : Private.pairs.all (test U bs 30 25 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_12_11 : Private.pairs.all (test U bs 30 25 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_12_13 : Private.pairs.all (test U bs 30 25 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_12_14 : Private.pairs.all (test U bs 30 25 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_12_19 : Private.pairs.all (test U bs 30 25 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_12_21 : Private.pairs.all (test U bs 30 25 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_12_22 : Private.pairs.all (test U bs 30 25 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_12_25 : Private.pairs.all (test U bs 30 25 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_12_26 : Private.pairs.all (test U bs 30 25 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_12_28 : Private.pairs.all (test U bs 30 25 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_12_7,x30_25_12_11,x30_25_12_13,x30_25_12_14,x30_25_12_19,x30_25_12_21,x30_25_12_22,x30_25_12_25,x30_25_12_26,x30_25_12_28,Bool.true_and]
theorem x30_25_17_7 : Private.pairs.all (test U bs 30 25 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_17_11 : Private.pairs.all (test U bs 30 25 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_17_13 : Private.pairs.all (test U bs 30 25 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_17_14 : Private.pairs.all (test U bs 30 25 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_17_19 : Private.pairs.all (test U bs 30 25 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_17_21 : Private.pairs.all (test U bs 30 25 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_17_22 : Private.pairs.all (test U bs 30 25 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_17_25 : Private.pairs.all (test U bs 30 25 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_17_26 : Private.pairs.all (test U bs 30 25 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_17_28 : Private.pairs.all (test U bs 30 25 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_17_7,x30_25_17_11,x30_25_17_13,x30_25_17_14,x30_25_17_19,x30_25_17_21,x30_25_17_22,x30_25_17_25,x30_25_17_26,x30_25_17_28,Bool.true_and]
theorem x30_25_18_7 : Private.pairs.all (test U bs 30 25 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_18_11 : Private.pairs.all (test U bs 30 25 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_18_13 : Private.pairs.all (test U bs 30 25 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_18_14 : Private.pairs.all (test U bs 30 25 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_18_19 : Private.pairs.all (test U bs 30 25 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_18_21 : Private.pairs.all (test U bs 30 25 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_18_22 : Private.pairs.all (test U bs 30 25 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_18_25 : Private.pairs.all (test U bs 30 25 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_18_26 : Private.pairs.all (test U bs 30 25 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_18_28 : Private.pairs.all (test U bs 30 25 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_18_7,x30_25_18_11,x30_25_18_13,x30_25_18_14,x30_25_18_19,x30_25_18_21,x30_25_18_22,x30_25_18_25,x30_25_18_26,x30_25_18_28,Bool.true_and]
theorem x30_25_20_7 : Private.pairs.all (test U bs 30 25 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_20_11 : Private.pairs.all (test U bs 30 25 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_20_13 : Private.pairs.all (test U bs 30 25 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_20_14 : Private.pairs.all (test U bs 30 25 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_20_19 : Private.pairs.all (test U bs 30 25 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_20_21 : Private.pairs.all (test U bs 30 25 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_20_22 : Private.pairs.all (test U bs 30 25 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_20_25 : Private.pairs.all (test U bs 30 25 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_20_26 : Private.pairs.all (test U bs 30 25 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_20_28 : Private.pairs.all (test U bs 30 25 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_20_7,x30_25_20_11,x30_25_20_13,x30_25_20_14,x30_25_20_19,x30_25_20_21,x30_25_20_22,x30_25_20_25,x30_25_20_26,x30_25_20_28,Bool.true_and]
theorem x30_25_24_7 : Private.pairs.all (test U bs 30 25 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_25_24_11 : Private.pairs.all (test U bs 30 25 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_25_24_13 : Private.pairs.all (test U bs 30 25 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_25_24_14 : Private.pairs.all (test U bs 30 25 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_25_24_19 : Private.pairs.all (test U bs 30 25 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_25_24_21 : Private.pairs.all (test U bs 30 25 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_25_24_22 : Private.pairs.all (test U bs 30 25 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_25_24_25 : Private.pairs.all (test U bs 30 25 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_25_24_26 : Private.pairs.all (test U bs 30 25 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_25_24_28 : Private.pairs.all (test U bs 30 25 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_25_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 25 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 25 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_25_24_7,x30_25_24_11,x30_25_24_13,x30_25_24_14,x30_25_24_19,x30_25_24_21,x30_25_24_22,x30_25_24_25,x30_25_24_26,x30_25_24_28,Bool.true_and]
theorem z30_25 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 25 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 25 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_25_3,y30_25_5,y30_25_6,y30_25_9,y30_25_10,y30_25_12,y30_25_17,y30_25_18,y30_25_20,y30_25_24,Bool.true_and]
theorem x30_26_3_7 : Private.pairs.all (test U bs 30 26 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_3_11 : Private.pairs.all (test U bs 30 26 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_3_13 : Private.pairs.all (test U bs 30 26 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_3_14 : Private.pairs.all (test U bs 30 26 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_3_19 : Private.pairs.all (test U bs 30 26 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_3_21 : Private.pairs.all (test U bs 30 26 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_3_22 : Private.pairs.all (test U bs 30 26 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_3_25 : Private.pairs.all (test U bs 30 26 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_3_26 : Private.pairs.all (test U bs 30 26 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_3_28 : Private.pairs.all (test U bs 30 26 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_3_7,x30_26_3_11,x30_26_3_13,x30_26_3_14,x30_26_3_19,x30_26_3_21,x30_26_3_22,x30_26_3_25,x30_26_3_26,x30_26_3_28,Bool.true_and]
theorem x30_26_5_7 : Private.pairs.all (test U bs 30 26 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_5_11 : Private.pairs.all (test U bs 30 26 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_5_13 : Private.pairs.all (test U bs 30 26 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_5_14 : Private.pairs.all (test U bs 30 26 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_5_19 : Private.pairs.all (test U bs 30 26 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_5_21 : Private.pairs.all (test U bs 30 26 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_5_22 : Private.pairs.all (test U bs 30 26 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_5_25 : Private.pairs.all (test U bs 30 26 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_5_26 : Private.pairs.all (test U bs 30 26 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_5_28 : Private.pairs.all (test U bs 30 26 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_5_7,x30_26_5_11,x30_26_5_13,x30_26_5_14,x30_26_5_19,x30_26_5_21,x30_26_5_22,x30_26_5_25,x30_26_5_26,x30_26_5_28,Bool.true_and]
theorem x30_26_6_7 : Private.pairs.all (test U bs 30 26 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_6_11 : Private.pairs.all (test U bs 30 26 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_6_13 : Private.pairs.all (test U bs 30 26 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_6_14 : Private.pairs.all (test U bs 30 26 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_6_19 : Private.pairs.all (test U bs 30 26 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_6_21 : Private.pairs.all (test U bs 30 26 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_6_22 : Private.pairs.all (test U bs 30 26 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_6_25 : Private.pairs.all (test U bs 30 26 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_6_26 : Private.pairs.all (test U bs 30 26 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_6_28 : Private.pairs.all (test U bs 30 26 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_6_7,x30_26_6_11,x30_26_6_13,x30_26_6_14,x30_26_6_19,x30_26_6_21,x30_26_6_22,x30_26_6_25,x30_26_6_26,x30_26_6_28,Bool.true_and]
theorem x30_26_9_7 : Private.pairs.all (test U bs 30 26 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_9_11 : Private.pairs.all (test U bs 30 26 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_9_13 : Private.pairs.all (test U bs 30 26 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_9_14 : Private.pairs.all (test U bs 30 26 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_9_19 : Private.pairs.all (test U bs 30 26 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_9_21 : Private.pairs.all (test U bs 30 26 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_9_22 : Private.pairs.all (test U bs 30 26 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_9_25 : Private.pairs.all (test U bs 30 26 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_9_26 : Private.pairs.all (test U bs 30 26 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_9_28 : Private.pairs.all (test U bs 30 26 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_9_7,x30_26_9_11,x30_26_9_13,x30_26_9_14,x30_26_9_19,x30_26_9_21,x30_26_9_22,x30_26_9_25,x30_26_9_26,x30_26_9_28,Bool.true_and]
theorem x30_26_10_7 : Private.pairs.all (test U bs 30 26 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_10_11 : Private.pairs.all (test U bs 30 26 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_10_13 : Private.pairs.all (test U bs 30 26 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_10_14 : Private.pairs.all (test U bs 30 26 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_10_19 : Private.pairs.all (test U bs 30 26 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_10_21 : Private.pairs.all (test U bs 30 26 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_10_22 : Private.pairs.all (test U bs 30 26 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_10_25 : Private.pairs.all (test U bs 30 26 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_10_26 : Private.pairs.all (test U bs 30 26 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_10_28 : Private.pairs.all (test U bs 30 26 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_10_7,x30_26_10_11,x30_26_10_13,x30_26_10_14,x30_26_10_19,x30_26_10_21,x30_26_10_22,x30_26_10_25,x30_26_10_26,x30_26_10_28,Bool.true_and]
theorem x30_26_12_7 : Private.pairs.all (test U bs 30 26 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_12_11 : Private.pairs.all (test U bs 30 26 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_12_13 : Private.pairs.all (test U bs 30 26 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_12_14 : Private.pairs.all (test U bs 30 26 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_12_19 : Private.pairs.all (test U bs 30 26 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_12_21 : Private.pairs.all (test U bs 30 26 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_12_22 : Private.pairs.all (test U bs 30 26 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_12_25 : Private.pairs.all (test U bs 30 26 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_12_26 : Private.pairs.all (test U bs 30 26 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_12_28 : Private.pairs.all (test U bs 30 26 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_12_7,x30_26_12_11,x30_26_12_13,x30_26_12_14,x30_26_12_19,x30_26_12_21,x30_26_12_22,x30_26_12_25,x30_26_12_26,x30_26_12_28,Bool.true_and]
theorem x30_26_17_7 : Private.pairs.all (test U bs 30 26 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_17_11 : Private.pairs.all (test U bs 30 26 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_17_13 : Private.pairs.all (test U bs 30 26 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_17_14 : Private.pairs.all (test U bs 30 26 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_17_19 : Private.pairs.all (test U bs 30 26 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_17_21 : Private.pairs.all (test U bs 30 26 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_17_22 : Private.pairs.all (test U bs 30 26 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_17_25 : Private.pairs.all (test U bs 30 26 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_17_26 : Private.pairs.all (test U bs 30 26 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_17_28 : Private.pairs.all (test U bs 30 26 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_17_7,x30_26_17_11,x30_26_17_13,x30_26_17_14,x30_26_17_19,x30_26_17_21,x30_26_17_22,x30_26_17_25,x30_26_17_26,x30_26_17_28,Bool.true_and]
theorem x30_26_18_7 : Private.pairs.all (test U bs 30 26 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_18_11 : Private.pairs.all (test U bs 30 26 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_18_13 : Private.pairs.all (test U bs 30 26 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_18_14 : Private.pairs.all (test U bs 30 26 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_18_19 : Private.pairs.all (test U bs 30 26 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_18_21 : Private.pairs.all (test U bs 30 26 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_18_22 : Private.pairs.all (test U bs 30 26 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_18_25 : Private.pairs.all (test U bs 30 26 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_18_26 : Private.pairs.all (test U bs 30 26 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_18_28 : Private.pairs.all (test U bs 30 26 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_18_7,x30_26_18_11,x30_26_18_13,x30_26_18_14,x30_26_18_19,x30_26_18_21,x30_26_18_22,x30_26_18_25,x30_26_18_26,x30_26_18_28,Bool.true_and]
theorem x30_26_20_7 : Private.pairs.all (test U bs 30 26 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_20_11 : Private.pairs.all (test U bs 30 26 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_20_13 : Private.pairs.all (test U bs 30 26 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_20_14 : Private.pairs.all (test U bs 30 26 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_20_19 : Private.pairs.all (test U bs 30 26 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_20_21 : Private.pairs.all (test U bs 30 26 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_20_22 : Private.pairs.all (test U bs 30 26 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_20_25 : Private.pairs.all (test U bs 30 26 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_20_26 : Private.pairs.all (test U bs 30 26 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_20_28 : Private.pairs.all (test U bs 30 26 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_20_7,x30_26_20_11,x30_26_20_13,x30_26_20_14,x30_26_20_19,x30_26_20_21,x30_26_20_22,x30_26_20_25,x30_26_20_26,x30_26_20_28,Bool.true_and]
theorem x30_26_24_7 : Private.pairs.all (test U bs 30 26 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_26_24_11 : Private.pairs.all (test U bs 30 26 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_26_24_13 : Private.pairs.all (test U bs 30 26 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_26_24_14 : Private.pairs.all (test U bs 30 26 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_26_24_19 : Private.pairs.all (test U bs 30 26 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_26_24_21 : Private.pairs.all (test U bs 30 26 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_26_24_22 : Private.pairs.all (test U bs 30 26 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_26_24_25 : Private.pairs.all (test U bs 30 26 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_26_24_26 : Private.pairs.all (test U bs 30 26 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_26_24_28 : Private.pairs.all (test U bs 30 26 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_26_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 26 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 26 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_26_24_7,x30_26_24_11,x30_26_24_13,x30_26_24_14,x30_26_24_19,x30_26_24_21,x30_26_24_22,x30_26_24_25,x30_26_24_26,x30_26_24_28,Bool.true_and]
theorem z30_26 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 26 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 26 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_26_3,y30_26_5,y30_26_6,y30_26_9,y30_26_10,y30_26_12,y30_26_17,y30_26_18,y30_26_20,y30_26_24,Bool.true_and]
theorem x30_28_3_7 : Private.pairs.all (test U bs 30 28 3 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_3_11 : Private.pairs.all (test U bs 30 28 3 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_3_13 : Private.pairs.all (test U bs 30 28 3 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_3_14 : Private.pairs.all (test U bs 30 28 3 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_3_19 : Private.pairs.all (test U bs 30 28 3 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_3_21 : Private.pairs.all (test U bs 30 28 3 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_3_22 : Private.pairs.all (test U bs 30 28 3 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_3_25 : Private.pairs.all (test U bs 30 28 3 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_3_26 : Private.pairs.all (test U bs 30 28 3 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_3_28 : Private.pairs.all (test U bs 30 28 3 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_3 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 3 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 3 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_3_7,x30_28_3_11,x30_28_3_13,x30_28_3_14,x30_28_3_19,x30_28_3_21,x30_28_3_22,x30_28_3_25,x30_28_3_26,x30_28_3_28,Bool.true_and]
theorem x30_28_5_7 : Private.pairs.all (test U bs 30 28 5 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_5_11 : Private.pairs.all (test U bs 30 28 5 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_5_13 : Private.pairs.all (test U bs 30 28 5 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_5_14 : Private.pairs.all (test U bs 30 28 5 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_5_19 : Private.pairs.all (test U bs 30 28 5 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_5_21 : Private.pairs.all (test U bs 30 28 5 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_5_22 : Private.pairs.all (test U bs 30 28 5 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_5_25 : Private.pairs.all (test U bs 30 28 5 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_5_26 : Private.pairs.all (test U bs 30 28 5 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_5_28 : Private.pairs.all (test U bs 30 28 5 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_5 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 5 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 5 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_5_7,x30_28_5_11,x30_28_5_13,x30_28_5_14,x30_28_5_19,x30_28_5_21,x30_28_5_22,x30_28_5_25,x30_28_5_26,x30_28_5_28,Bool.true_and]
theorem x30_28_6_7 : Private.pairs.all (test U bs 30 28 6 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_6_11 : Private.pairs.all (test U bs 30 28 6 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_6_13 : Private.pairs.all (test U bs 30 28 6 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_6_14 : Private.pairs.all (test U bs 30 28 6 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_6_19 : Private.pairs.all (test U bs 30 28 6 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_6_21 : Private.pairs.all (test U bs 30 28 6 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_6_22 : Private.pairs.all (test U bs 30 28 6 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_6_25 : Private.pairs.all (test U bs 30 28 6 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_6_26 : Private.pairs.all (test U bs 30 28 6 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_6_28 : Private.pairs.all (test U bs 30 28 6 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_6 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 6 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 6 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_6_7,x30_28_6_11,x30_28_6_13,x30_28_6_14,x30_28_6_19,x30_28_6_21,x30_28_6_22,x30_28_6_25,x30_28_6_26,x30_28_6_28,Bool.true_and]
theorem x30_28_9_7 : Private.pairs.all (test U bs 30 28 9 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_9_11 : Private.pairs.all (test U bs 30 28 9 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_9_13 : Private.pairs.all (test U bs 30 28 9 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_9_14 : Private.pairs.all (test U bs 30 28 9 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_9_19 : Private.pairs.all (test U bs 30 28 9 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_9_21 : Private.pairs.all (test U bs 30 28 9 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_9_22 : Private.pairs.all (test U bs 30 28 9 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_9_25 : Private.pairs.all (test U bs 30 28 9 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_9_26 : Private.pairs.all (test U bs 30 28 9 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_9_28 : Private.pairs.all (test U bs 30 28 9 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_9 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 9 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 9 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_9_7,x30_28_9_11,x30_28_9_13,x30_28_9_14,x30_28_9_19,x30_28_9_21,x30_28_9_22,x30_28_9_25,x30_28_9_26,x30_28_9_28,Bool.true_and]
theorem x30_28_10_7 : Private.pairs.all (test U bs 30 28 10 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_10_11 : Private.pairs.all (test U bs 30 28 10 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_10_13 : Private.pairs.all (test U bs 30 28 10 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_10_14 : Private.pairs.all (test U bs 30 28 10 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_10_19 : Private.pairs.all (test U bs 30 28 10 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_10_21 : Private.pairs.all (test U bs 30 28 10 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_10_22 : Private.pairs.all (test U bs 30 28 10 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_10_25 : Private.pairs.all (test U bs 30 28 10 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_10_26 : Private.pairs.all (test U bs 30 28 10 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_10_28 : Private.pairs.all (test U bs 30 28 10 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_10 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 10 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 10 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_10_7,x30_28_10_11,x30_28_10_13,x30_28_10_14,x30_28_10_19,x30_28_10_21,x30_28_10_22,x30_28_10_25,x30_28_10_26,x30_28_10_28,Bool.true_and]
theorem x30_28_12_7 : Private.pairs.all (test U bs 30 28 12 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_12_11 : Private.pairs.all (test U bs 30 28 12 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_12_13 : Private.pairs.all (test U bs 30 28 12 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_12_14 : Private.pairs.all (test U bs 30 28 12 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_12_19 : Private.pairs.all (test U bs 30 28 12 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_12_21 : Private.pairs.all (test U bs 30 28 12 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_12_22 : Private.pairs.all (test U bs 30 28 12 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_12_25 : Private.pairs.all (test U bs 30 28 12 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_12_26 : Private.pairs.all (test U bs 30 28 12 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_12_28 : Private.pairs.all (test U bs 30 28 12 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_12 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 12 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 12 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_12_7,x30_28_12_11,x30_28_12_13,x30_28_12_14,x30_28_12_19,x30_28_12_21,x30_28_12_22,x30_28_12_25,x30_28_12_26,x30_28_12_28,Bool.true_and]
theorem x30_28_17_7 : Private.pairs.all (test U bs 30 28 17 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_17_11 : Private.pairs.all (test U bs 30 28 17 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_17_13 : Private.pairs.all (test U bs 30 28 17 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_17_14 : Private.pairs.all (test U bs 30 28 17 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_17_19 : Private.pairs.all (test U bs 30 28 17 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_17_21 : Private.pairs.all (test U bs 30 28 17 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_17_22 : Private.pairs.all (test U bs 30 28 17 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_17_25 : Private.pairs.all (test U bs 30 28 17 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_17_26 : Private.pairs.all (test U bs 30 28 17 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_17_28 : Private.pairs.all (test U bs 30 28 17 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_17 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 17 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 17 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_17_7,x30_28_17_11,x30_28_17_13,x30_28_17_14,x30_28_17_19,x30_28_17_21,x30_28_17_22,x30_28_17_25,x30_28_17_26,x30_28_17_28,Bool.true_and]
theorem x30_28_18_7 : Private.pairs.all (test U bs 30 28 18 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_18_11 : Private.pairs.all (test U bs 30 28 18 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_18_13 : Private.pairs.all (test U bs 30 28 18 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_18_14 : Private.pairs.all (test U bs 30 28 18 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_18_19 : Private.pairs.all (test U bs 30 28 18 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_18_21 : Private.pairs.all (test U bs 30 28 18 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_18_22 : Private.pairs.all (test U bs 30 28 18 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_18_25 : Private.pairs.all (test U bs 30 28 18 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_18_26 : Private.pairs.all (test U bs 30 28 18 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_18_28 : Private.pairs.all (test U bs 30 28 18 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_18 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 18 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 18 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_18_7,x30_28_18_11,x30_28_18_13,x30_28_18_14,x30_28_18_19,x30_28_18_21,x30_28_18_22,x30_28_18_25,x30_28_18_26,x30_28_18_28,Bool.true_and]
theorem x30_28_20_7 : Private.pairs.all (test U bs 30 28 20 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_20_11 : Private.pairs.all (test U bs 30 28 20 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_20_13 : Private.pairs.all (test U bs 30 28 20 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_20_14 : Private.pairs.all (test U bs 30 28 20 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_20_19 : Private.pairs.all (test U bs 30 28 20 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_20_21 : Private.pairs.all (test U bs 30 28 20 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_20_22 : Private.pairs.all (test U bs 30 28 20 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_20_25 : Private.pairs.all (test U bs 30 28 20 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_20_26 : Private.pairs.all (test U bs 30 28 20 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_20_28 : Private.pairs.all (test U bs 30 28 20 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_20 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 20 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 20 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_20_7,x30_28_20_11,x30_28_20_13,x30_28_20_14,x30_28_20_19,x30_28_20_21,x30_28_20_22,x30_28_20_25,x30_28_20_26,x30_28_20_28,Bool.true_and]
theorem x30_28_24_7 : Private.pairs.all (test U bs 30 28 24 7) = true := by apply NatCube.single_sound (a := 7) (by decide); decide +kernel
theorem x30_28_24_11 : Private.pairs.all (test U bs 30 28 24 11) = true := by apply NatCube.single_sound (a := 11) (by decide); decide +kernel
theorem x30_28_24_13 : Private.pairs.all (test U bs 30 28 24 13) = true := by apply NatCube.single_sound (a := 13) (by decide); decide +kernel
theorem x30_28_24_14 : Private.pairs.all (test U bs 30 28 24 14) = true := by apply NatCube.single_sound (a := 14) (by decide); decide +kernel
theorem x30_28_24_19 : Private.pairs.all (test U bs 30 28 24 19) = true := by apply NatCube.single_sound (a := 19) (by decide); decide +kernel
theorem x30_28_24_21 : Private.pairs.all (test U bs 30 28 24 21) = true := by apply NatCube.single_sound (a := 21) (by decide); decide +kernel
theorem x30_28_24_22 : Private.pairs.all (test U bs 30 28 24 22) = true := by apply NatCube.single_sound (a := 22) (by decide); decide +kernel
theorem x30_28_24_25 : Private.pairs.all (test U bs 30 28 24 25) = true := by apply NatCube.single_sound (a := 25) (by decide); decide +kernel
theorem x30_28_24_26 : Private.pairs.all (test U bs 30 28 24 26) = true := by apply NatCube.single_sound (a := 26) (by decide); decide +kernel
theorem x30_28_24_28 : Private.pairs.all (test U bs 30 28 24 28) = true := by apply NatCube.single_sound (a := 28) (by decide); decide +kernel
theorem y30_28_24 : Private.triples.all (fun a => Private.pairs.all (test U bs 30 28 24 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.pairs.all (test U bs 30 28 24 a)) = true
  simp only [List.all_cons,List.all_nil,x30_28_24_7,x30_28_24_11,x30_28_24_13,x30_28_24_14,x30_28_24_19,x30_28_24_21,x30_28_24_22,x30_28_24_25,x30_28_24_26,x30_28_24_28,Bool.true_and]
theorem z30_28 : Private.pairs.all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 28 r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 28 r a)) = true
  simp only [List.all_cons,List.all_nil,y30_28_3,y30_28_5,y30_28_6,y30_28_9,y30_28_10,y30_28_12,y30_28_17,y30_28_18,y30_28_20,y30_28_24,Bool.true_and]
theorem slab30 : Private.triples.all (fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 t r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs 30 t r a)) = true
  simp only [List.all_cons,List.all_nil,z30_7,z30_11,z30_13,z30_14,z30_19,z30_21,z30_22,z30_25,z30_26,z30_28,Bool.true_and]
end PC000657.Edge.OneDiag.Run
#print axioms PC000657.Edge.OneDiag.Run.slab30
