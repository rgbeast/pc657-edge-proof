module
public import EdgeCenterParams
public import EdgeCubeTests
@[expose] public section
namespace PC000657.Edge.Center.Run
open Private (triples M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem x14_3_7_7 : Private.triples.all (test U bs 14 3 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_7_11 : Private.triples.all (test U bs 14 3 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_7_13 : Private.triples.all (test U bs 14 3 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_7_14 : Private.triples.all (test U bs 14 3 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_7_19 : Private.triples.all (test U bs 14 3 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_7_21 : Private.triples.all (test U bs 14 3 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_7_22 : Private.triples.all (test U bs 14 3 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_7_25 : Private.triples.all (test U bs 14 3 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_7_26 : Private.triples.all (test U bs 14 3 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_7_28 : Private.triples.all (test U bs 14 3 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_7_7,x14_3_7_11,x14_3_7_13,x14_3_7_14,x14_3_7_19,x14_3_7_21,x14_3_7_22,x14_3_7_25,x14_3_7_26,x14_3_7_28,Bool.true_and]
theorem x14_3_11_7 : Private.triples.all (test U bs 14 3 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_11_11 : Private.triples.all (test U bs 14 3 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_11_13 : Private.triples.all (test U bs 14 3 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_11_14 : Private.triples.all (test U bs 14 3 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_11_19 : Private.triples.all (test U bs 14 3 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_11_21 : Private.triples.all (test U bs 14 3 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_11_22 : Private.triples.all (test U bs 14 3 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_11_25 : Private.triples.all (test U bs 14 3 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_11_26 : Private.triples.all (test U bs 14 3 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_11_28 : Private.triples.all (test U bs 14 3 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_11_7,x14_3_11_11,x14_3_11_13,x14_3_11_14,x14_3_11_19,x14_3_11_21,x14_3_11_22,x14_3_11_25,x14_3_11_26,x14_3_11_28,Bool.true_and]
theorem x14_3_13_7 : Private.triples.all (test U bs 14 3 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_13_11 : Private.triples.all (test U bs 14 3 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_13_13 : Private.triples.all (test U bs 14 3 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_13_14 : Private.triples.all (test U bs 14 3 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_13_19 : Private.triples.all (test U bs 14 3 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_13_21 : Private.triples.all (test U bs 14 3 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_13_22 : Private.triples.all (test U bs 14 3 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_13_25 : Private.triples.all (test U bs 14 3 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_13_26 : Private.triples.all (test U bs 14 3 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_13_28 : Private.triples.all (test U bs 14 3 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_13_7,x14_3_13_11,x14_3_13_13,x14_3_13_14,x14_3_13_19,x14_3_13_21,x14_3_13_22,x14_3_13_25,x14_3_13_26,x14_3_13_28,Bool.true_and]
theorem x14_3_14_7 : Private.triples.all (test U bs 14 3 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_14_11 : Private.triples.all (test U bs 14 3 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_14_13 : Private.triples.all (test U bs 14 3 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_14_14 : Private.triples.all (test U bs 14 3 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_14_19 : Private.triples.all (test U bs 14 3 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_14_21 : Private.triples.all (test U bs 14 3 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_14_22 : Private.triples.all (test U bs 14 3 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_14_25 : Private.triples.all (test U bs 14 3 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_14_26 : Private.triples.all (test U bs 14 3 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_14_28 : Private.triples.all (test U bs 14 3 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_14_7,x14_3_14_11,x14_3_14_13,x14_3_14_14,x14_3_14_19,x14_3_14_21,x14_3_14_22,x14_3_14_25,x14_3_14_26,x14_3_14_28,Bool.true_and]
theorem x14_3_19_7 : Private.triples.all (test U bs 14 3 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_19_11 : Private.triples.all (test U bs 14 3 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_19_13 : Private.triples.all (test U bs 14 3 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_19_14 : Private.triples.all (test U bs 14 3 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_19_19 : Private.triples.all (test U bs 14 3 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_19_21 : Private.triples.all (test U bs 14 3 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_19_22 : Private.triples.all (test U bs 14 3 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_19_25 : Private.triples.all (test U bs 14 3 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_19_26 : Private.triples.all (test U bs 14 3 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_19_28 : Private.triples.all (test U bs 14 3 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_19_7,x14_3_19_11,x14_3_19_13,x14_3_19_14,x14_3_19_19,x14_3_19_21,x14_3_19_22,x14_3_19_25,x14_3_19_26,x14_3_19_28,Bool.true_and]
theorem x14_3_21_7 : Private.triples.all (test U bs 14 3 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_21_11 : Private.triples.all (test U bs 14 3 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_21_13 : Private.triples.all (test U bs 14 3 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_21_14 : Private.triples.all (test U bs 14 3 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_21_19 : Private.triples.all (test U bs 14 3 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_21_21 : Private.triples.all (test U bs 14 3 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_21_22 : Private.triples.all (test U bs 14 3 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_21_25 : Private.triples.all (test U bs 14 3 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_21_26 : Private.triples.all (test U bs 14 3 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_21_28 : Private.triples.all (test U bs 14 3 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_21_7,x14_3_21_11,x14_3_21_13,x14_3_21_14,x14_3_21_19,x14_3_21_21,x14_3_21_22,x14_3_21_25,x14_3_21_26,x14_3_21_28,Bool.true_and]
theorem x14_3_22_7 : Private.triples.all (test U bs 14 3 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_22_11 : Private.triples.all (test U bs 14 3 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_22_13 : Private.triples.all (test U bs 14 3 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_22_14 : Private.triples.all (test U bs 14 3 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_22_19 : Private.triples.all (test U bs 14 3 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_22_21 : Private.triples.all (test U bs 14 3 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_22_22 : Private.triples.all (test U bs 14 3 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_22_25 : Private.triples.all (test U bs 14 3 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_22_26 : Private.triples.all (test U bs 14 3 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_22_28 : Private.triples.all (test U bs 14 3 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_22_7,x14_3_22_11,x14_3_22_13,x14_3_22_14,x14_3_22_19,x14_3_22_21,x14_3_22_22,x14_3_22_25,x14_3_22_26,x14_3_22_28,Bool.true_and]
theorem x14_3_25_7 : Private.triples.all (test U bs 14 3 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_25_11 : Private.triples.all (test U bs 14 3 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_25_13 : Private.triples.all (test U bs 14 3 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_25_14 : Private.triples.all (test U bs 14 3 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_25_19 : Private.triples.all (test U bs 14 3 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_25_21 : Private.triples.all (test U bs 14 3 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_25_22 : Private.triples.all (test U bs 14 3 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_25_25 : Private.triples.all (test U bs 14 3 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_25_26 : Private.triples.all (test U bs 14 3 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_25_28 : Private.triples.all (test U bs 14 3 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_25_7,x14_3_25_11,x14_3_25_13,x14_3_25_14,x14_3_25_19,x14_3_25_21,x14_3_25_22,x14_3_25_25,x14_3_25_26,x14_3_25_28,Bool.true_and]
theorem x14_3_26_7 : Private.triples.all (test U bs 14 3 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_26_11 : Private.triples.all (test U bs 14 3 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_26_13 : Private.triples.all (test U bs 14 3 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_26_14 : Private.triples.all (test U bs 14 3 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_26_19 : Private.triples.all (test U bs 14 3 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_26_21 : Private.triples.all (test U bs 14 3 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_26_22 : Private.triples.all (test U bs 14 3 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_26_25 : Private.triples.all (test U bs 14 3 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_26_26 : Private.triples.all (test U bs 14 3 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_26_28 : Private.triples.all (test U bs 14 3 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_26_7,x14_3_26_11,x14_3_26_13,x14_3_26_14,x14_3_26_19,x14_3_26_21,x14_3_26_22,x14_3_26_25,x14_3_26_26,x14_3_26_28,Bool.true_and]
theorem x14_3_28_7 : Private.triples.all (test U bs 14 3 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_3_28_11 : Private.triples.all (test U bs 14 3 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_3_28_13 : Private.triples.all (test U bs 14 3 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_3_28_14 : Private.triples.all (test U bs 14 3 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_3_28_19 : Private.triples.all (test U bs 14 3 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_3_28_21 : Private.triples.all (test U bs 14 3 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_3_28_22 : Private.triples.all (test U bs 14 3 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_3_28_25 : Private.triples.all (test U bs 14 3 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_3_28_26 : Private.triples.all (test U bs 14 3 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_3_28_28 : Private.triples.all (test U bs 14 3 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_3_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 3 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 3 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_3_28_7,x14_3_28_11,x14_3_28_13,x14_3_28_14,x14_3_28_19,x14_3_28_21,x14_3_28_22,x14_3_28_25,x14_3_28_26,x14_3_28_28,Bool.true_and]
theorem z14_3 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 3 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 3 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_3_7,y14_3_11,y14_3_13,y14_3_14,y14_3_19,y14_3_21,y14_3_22,y14_3_25,y14_3_26,y14_3_28,Bool.true_and]
theorem x14_5_7_7 : Private.triples.all (test U bs 14 5 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_7_11 : Private.triples.all (test U bs 14 5 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_7_13 : Private.triples.all (test U bs 14 5 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_7_14 : Private.triples.all (test U bs 14 5 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_7_19 : Private.triples.all (test U bs 14 5 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_7_21 : Private.triples.all (test U bs 14 5 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_7_22 : Private.triples.all (test U bs 14 5 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_7_25 : Private.triples.all (test U bs 14 5 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_7_26 : Private.triples.all (test U bs 14 5 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_7_28 : Private.triples.all (test U bs 14 5 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_7_7,x14_5_7_11,x14_5_7_13,x14_5_7_14,x14_5_7_19,x14_5_7_21,x14_5_7_22,x14_5_7_25,x14_5_7_26,x14_5_7_28,Bool.true_and]
theorem x14_5_11_7 : Private.triples.all (test U bs 14 5 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_11_11 : Private.triples.all (test U bs 14 5 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_11_13 : Private.triples.all (test U bs 14 5 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_11_14 : Private.triples.all (test U bs 14 5 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_11_19 : Private.triples.all (test U bs 14 5 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_11_21 : Private.triples.all (test U bs 14 5 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_11_22 : Private.triples.all (test U bs 14 5 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_11_25 : Private.triples.all (test U bs 14 5 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_11_26 : Private.triples.all (test U bs 14 5 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_11_28 : Private.triples.all (test U bs 14 5 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_11_7,x14_5_11_11,x14_5_11_13,x14_5_11_14,x14_5_11_19,x14_5_11_21,x14_5_11_22,x14_5_11_25,x14_5_11_26,x14_5_11_28,Bool.true_and]
theorem x14_5_13_7 : Private.triples.all (test U bs 14 5 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_13_11 : Private.triples.all (test U bs 14 5 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_13_13 : Private.triples.all (test U bs 14 5 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_13_14 : Private.triples.all (test U bs 14 5 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_13_19 : Private.triples.all (test U bs 14 5 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_13_21 : Private.triples.all (test U bs 14 5 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_13_22 : Private.triples.all (test U bs 14 5 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_13_25 : Private.triples.all (test U bs 14 5 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_13_26 : Private.triples.all (test U bs 14 5 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_13_28 : Private.triples.all (test U bs 14 5 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_13_7,x14_5_13_11,x14_5_13_13,x14_5_13_14,x14_5_13_19,x14_5_13_21,x14_5_13_22,x14_5_13_25,x14_5_13_26,x14_5_13_28,Bool.true_and]
theorem x14_5_14_7 : Private.triples.all (test U bs 14 5 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_14_11 : Private.triples.all (test U bs 14 5 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_14_13 : Private.triples.all (test U bs 14 5 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_14_14 : Private.triples.all (test U bs 14 5 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_14_19 : Private.triples.all (test U bs 14 5 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_14_21 : Private.triples.all (test U bs 14 5 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_14_22 : Private.triples.all (test U bs 14 5 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_14_25 : Private.triples.all (test U bs 14 5 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_14_26 : Private.triples.all (test U bs 14 5 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_14_28 : Private.triples.all (test U bs 14 5 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_14_7,x14_5_14_11,x14_5_14_13,x14_5_14_14,x14_5_14_19,x14_5_14_21,x14_5_14_22,x14_5_14_25,x14_5_14_26,x14_5_14_28,Bool.true_and]
theorem x14_5_19_7 : Private.triples.all (test U bs 14 5 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_19_11 : Private.triples.all (test U bs 14 5 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_19_13 : Private.triples.all (test U bs 14 5 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_19_14 : Private.triples.all (test U bs 14 5 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_19_19 : Private.triples.all (test U bs 14 5 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_19_21 : Private.triples.all (test U bs 14 5 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_19_22 : Private.triples.all (test U bs 14 5 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_19_25 : Private.triples.all (test U bs 14 5 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_19_26 : Private.triples.all (test U bs 14 5 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_19_28 : Private.triples.all (test U bs 14 5 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_19_7,x14_5_19_11,x14_5_19_13,x14_5_19_14,x14_5_19_19,x14_5_19_21,x14_5_19_22,x14_5_19_25,x14_5_19_26,x14_5_19_28,Bool.true_and]
theorem x14_5_21_7 : Private.triples.all (test U bs 14 5 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_21_11 : Private.triples.all (test U bs 14 5 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_21_13 : Private.triples.all (test U bs 14 5 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_21_14 : Private.triples.all (test U bs 14 5 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_21_19 : Private.triples.all (test U bs 14 5 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_21_21 : Private.triples.all (test U bs 14 5 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_21_22 : Private.triples.all (test U bs 14 5 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_21_25 : Private.triples.all (test U bs 14 5 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_21_26 : Private.triples.all (test U bs 14 5 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_21_28 : Private.triples.all (test U bs 14 5 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_21_7,x14_5_21_11,x14_5_21_13,x14_5_21_14,x14_5_21_19,x14_5_21_21,x14_5_21_22,x14_5_21_25,x14_5_21_26,x14_5_21_28,Bool.true_and]
theorem x14_5_22_7 : Private.triples.all (test U bs 14 5 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_22_11 : Private.triples.all (test U bs 14 5 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_22_13 : Private.triples.all (test U bs 14 5 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_22_14 : Private.triples.all (test U bs 14 5 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_22_19 : Private.triples.all (test U bs 14 5 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_22_21 : Private.triples.all (test U bs 14 5 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_22_22 : Private.triples.all (test U bs 14 5 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_22_25 : Private.triples.all (test U bs 14 5 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_22_26 : Private.triples.all (test U bs 14 5 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_22_28 : Private.triples.all (test U bs 14 5 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_22_7,x14_5_22_11,x14_5_22_13,x14_5_22_14,x14_5_22_19,x14_5_22_21,x14_5_22_22,x14_5_22_25,x14_5_22_26,x14_5_22_28,Bool.true_and]
theorem x14_5_25_7 : Private.triples.all (test U bs 14 5 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_25_11 : Private.triples.all (test U bs 14 5 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_25_13 : Private.triples.all (test U bs 14 5 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_25_14 : Private.triples.all (test U bs 14 5 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_25_19 : Private.triples.all (test U bs 14 5 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_25_21 : Private.triples.all (test U bs 14 5 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_25_22 : Private.triples.all (test U bs 14 5 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_25_25 : Private.triples.all (test U bs 14 5 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_25_26 : Private.triples.all (test U bs 14 5 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_25_28 : Private.triples.all (test U bs 14 5 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_25_7,x14_5_25_11,x14_5_25_13,x14_5_25_14,x14_5_25_19,x14_5_25_21,x14_5_25_22,x14_5_25_25,x14_5_25_26,x14_5_25_28,Bool.true_and]
theorem x14_5_26_7 : Private.triples.all (test U bs 14 5 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_26_11 : Private.triples.all (test U bs 14 5 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_26_13 : Private.triples.all (test U bs 14 5 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_26_14 : Private.triples.all (test U bs 14 5 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_26_19 : Private.triples.all (test U bs 14 5 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_26_21 : Private.triples.all (test U bs 14 5 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_26_22 : Private.triples.all (test U bs 14 5 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_26_25 : Private.triples.all (test U bs 14 5 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_26_26 : Private.triples.all (test U bs 14 5 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_26_28 : Private.triples.all (test U bs 14 5 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_26_7,x14_5_26_11,x14_5_26_13,x14_5_26_14,x14_5_26_19,x14_5_26_21,x14_5_26_22,x14_5_26_25,x14_5_26_26,x14_5_26_28,Bool.true_and]
theorem x14_5_28_7 : Private.triples.all (test U bs 14 5 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_5_28_11 : Private.triples.all (test U bs 14 5 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_5_28_13 : Private.triples.all (test U bs 14 5 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_5_28_14 : Private.triples.all (test U bs 14 5 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_5_28_19 : Private.triples.all (test U bs 14 5 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_5_28_21 : Private.triples.all (test U bs 14 5 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_5_28_22 : Private.triples.all (test U bs 14 5 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_5_28_25 : Private.triples.all (test U bs 14 5 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_5_28_26 : Private.triples.all (test U bs 14 5 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_5_28_28 : Private.triples.all (test U bs 14 5 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_5_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 5 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 5 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_5_28_7,x14_5_28_11,x14_5_28_13,x14_5_28_14,x14_5_28_19,x14_5_28_21,x14_5_28_22,x14_5_28_25,x14_5_28_26,x14_5_28_28,Bool.true_and]
theorem z14_5 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 5 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 5 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_5_7,y14_5_11,y14_5_13,y14_5_14,y14_5_19,y14_5_21,y14_5_22,y14_5_25,y14_5_26,y14_5_28,Bool.true_and]
theorem x14_6_7_7 : Private.triples.all (test U bs 14 6 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_7_11 : Private.triples.all (test U bs 14 6 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_7_13 : Private.triples.all (test U bs 14 6 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_7_14 : Private.triples.all (test U bs 14 6 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_7_19 : Private.triples.all (test U bs 14 6 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_7_21 : Private.triples.all (test U bs 14 6 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_7_22 : Private.triples.all (test U bs 14 6 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_7_25 : Private.triples.all (test U bs 14 6 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_7_26 : Private.triples.all (test U bs 14 6 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_7_28 : Private.triples.all (test U bs 14 6 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_7_7,x14_6_7_11,x14_6_7_13,x14_6_7_14,x14_6_7_19,x14_6_7_21,x14_6_7_22,x14_6_7_25,x14_6_7_26,x14_6_7_28,Bool.true_and]
theorem x14_6_11_7 : Private.triples.all (test U bs 14 6 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_11_11 : Private.triples.all (test U bs 14 6 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_11_13 : Private.triples.all (test U bs 14 6 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_11_14 : Private.triples.all (test U bs 14 6 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_11_19 : Private.triples.all (test U bs 14 6 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_11_21 : Private.triples.all (test U bs 14 6 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_11_22 : Private.triples.all (test U bs 14 6 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_11_25 : Private.triples.all (test U bs 14 6 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_11_26 : Private.triples.all (test U bs 14 6 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_11_28 : Private.triples.all (test U bs 14 6 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_11_7,x14_6_11_11,x14_6_11_13,x14_6_11_14,x14_6_11_19,x14_6_11_21,x14_6_11_22,x14_6_11_25,x14_6_11_26,x14_6_11_28,Bool.true_and]
theorem x14_6_13_7 : Private.triples.all (test U bs 14 6 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_13_11 : Private.triples.all (test U bs 14 6 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_13_13 : Private.triples.all (test U bs 14 6 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_13_14 : Private.triples.all (test U bs 14 6 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_13_19 : Private.triples.all (test U bs 14 6 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_13_21 : Private.triples.all (test U bs 14 6 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_13_22 : Private.triples.all (test U bs 14 6 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_13_25 : Private.triples.all (test U bs 14 6 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_13_26 : Private.triples.all (test U bs 14 6 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_13_28 : Private.triples.all (test U bs 14 6 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_13_7,x14_6_13_11,x14_6_13_13,x14_6_13_14,x14_6_13_19,x14_6_13_21,x14_6_13_22,x14_6_13_25,x14_6_13_26,x14_6_13_28,Bool.true_and]
theorem x14_6_14_7 : Private.triples.all (test U bs 14 6 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_14_11 : Private.triples.all (test U bs 14 6 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_14_13 : Private.triples.all (test U bs 14 6 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_14_14 : Private.triples.all (test U bs 14 6 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_14_19 : Private.triples.all (test U bs 14 6 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_14_21 : Private.triples.all (test U bs 14 6 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_14_22 : Private.triples.all (test U bs 14 6 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_14_25 : Private.triples.all (test U bs 14 6 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_14_26 : Private.triples.all (test U bs 14 6 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_14_28 : Private.triples.all (test U bs 14 6 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_14_7,x14_6_14_11,x14_6_14_13,x14_6_14_14,x14_6_14_19,x14_6_14_21,x14_6_14_22,x14_6_14_25,x14_6_14_26,x14_6_14_28,Bool.true_and]
theorem x14_6_19_7 : Private.triples.all (test U bs 14 6 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_19_11 : Private.triples.all (test U bs 14 6 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_19_13 : Private.triples.all (test U bs 14 6 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_19_14 : Private.triples.all (test U bs 14 6 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_19_19 : Private.triples.all (test U bs 14 6 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_19_21 : Private.triples.all (test U bs 14 6 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_19_22 : Private.triples.all (test U bs 14 6 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_19_25 : Private.triples.all (test U bs 14 6 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_19_26 : Private.triples.all (test U bs 14 6 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_19_28 : Private.triples.all (test U bs 14 6 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_19_7,x14_6_19_11,x14_6_19_13,x14_6_19_14,x14_6_19_19,x14_6_19_21,x14_6_19_22,x14_6_19_25,x14_6_19_26,x14_6_19_28,Bool.true_and]
theorem x14_6_21_7 : Private.triples.all (test U bs 14 6 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_21_11 : Private.triples.all (test U bs 14 6 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_21_13 : Private.triples.all (test U bs 14 6 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_21_14 : Private.triples.all (test U bs 14 6 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_21_19 : Private.triples.all (test U bs 14 6 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_21_21 : Private.triples.all (test U bs 14 6 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_21_22 : Private.triples.all (test U bs 14 6 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_21_25 : Private.triples.all (test U bs 14 6 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_21_26 : Private.triples.all (test U bs 14 6 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_21_28 : Private.triples.all (test U bs 14 6 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_21_7,x14_6_21_11,x14_6_21_13,x14_6_21_14,x14_6_21_19,x14_6_21_21,x14_6_21_22,x14_6_21_25,x14_6_21_26,x14_6_21_28,Bool.true_and]
theorem x14_6_22_7 : Private.triples.all (test U bs 14 6 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_22_11 : Private.triples.all (test U bs 14 6 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_22_13 : Private.triples.all (test U bs 14 6 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_22_14 : Private.triples.all (test U bs 14 6 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_22_19 : Private.triples.all (test U bs 14 6 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_22_21 : Private.triples.all (test U bs 14 6 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_22_22 : Private.triples.all (test U bs 14 6 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_22_25 : Private.triples.all (test U bs 14 6 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_22_26 : Private.triples.all (test U bs 14 6 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_22_28 : Private.triples.all (test U bs 14 6 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_22_7,x14_6_22_11,x14_6_22_13,x14_6_22_14,x14_6_22_19,x14_6_22_21,x14_6_22_22,x14_6_22_25,x14_6_22_26,x14_6_22_28,Bool.true_and]
theorem x14_6_25_7 : Private.triples.all (test U bs 14 6 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_25_11 : Private.triples.all (test U bs 14 6 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_25_13 : Private.triples.all (test U bs 14 6 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_25_14 : Private.triples.all (test U bs 14 6 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_25_19 : Private.triples.all (test U bs 14 6 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_25_21 : Private.triples.all (test U bs 14 6 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_25_22 : Private.triples.all (test U bs 14 6 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_25_25 : Private.triples.all (test U bs 14 6 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_25_26 : Private.triples.all (test U bs 14 6 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_25_28 : Private.triples.all (test U bs 14 6 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_25_7,x14_6_25_11,x14_6_25_13,x14_6_25_14,x14_6_25_19,x14_6_25_21,x14_6_25_22,x14_6_25_25,x14_6_25_26,x14_6_25_28,Bool.true_and]
theorem x14_6_26_7 : Private.triples.all (test U bs 14 6 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_26_11 : Private.triples.all (test U bs 14 6 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_26_13 : Private.triples.all (test U bs 14 6 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_26_14 : Private.triples.all (test U bs 14 6 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_26_19 : Private.triples.all (test U bs 14 6 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_26_21 : Private.triples.all (test U bs 14 6 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_26_22 : Private.triples.all (test U bs 14 6 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_26_25 : Private.triples.all (test U bs 14 6 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_26_26 : Private.triples.all (test U bs 14 6 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_26_28 : Private.triples.all (test U bs 14 6 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_26_7,x14_6_26_11,x14_6_26_13,x14_6_26_14,x14_6_26_19,x14_6_26_21,x14_6_26_22,x14_6_26_25,x14_6_26_26,x14_6_26_28,Bool.true_and]
theorem x14_6_28_7 : Private.triples.all (test U bs 14 6 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_6_28_11 : Private.triples.all (test U bs 14 6 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_6_28_13 : Private.triples.all (test U bs 14 6 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_6_28_14 : Private.triples.all (test U bs 14 6 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_6_28_19 : Private.triples.all (test U bs 14 6 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_6_28_21 : Private.triples.all (test U bs 14 6 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_6_28_22 : Private.triples.all (test U bs 14 6 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_6_28_25 : Private.triples.all (test U bs 14 6 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_6_28_26 : Private.triples.all (test U bs 14 6 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_6_28_28 : Private.triples.all (test U bs 14 6 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_6_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 6 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 6 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_6_28_7,x14_6_28_11,x14_6_28_13,x14_6_28_14,x14_6_28_19,x14_6_28_21,x14_6_28_22,x14_6_28_25,x14_6_28_26,x14_6_28_28,Bool.true_and]
theorem z14_6 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 6 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 6 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_6_7,y14_6_11,y14_6_13,y14_6_14,y14_6_19,y14_6_21,y14_6_22,y14_6_25,y14_6_26,y14_6_28,Bool.true_and]
theorem x14_9_7_7 : Private.triples.all (test U bs 14 9 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_7_11 : Private.triples.all (test U bs 14 9 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_7_13 : Private.triples.all (test U bs 14 9 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_7_14 : Private.triples.all (test U bs 14 9 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_7_19 : Private.triples.all (test U bs 14 9 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_7_21 : Private.triples.all (test U bs 14 9 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_7_22 : Private.triples.all (test U bs 14 9 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_7_25 : Private.triples.all (test U bs 14 9 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_7_26 : Private.triples.all (test U bs 14 9 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_7_28 : Private.triples.all (test U bs 14 9 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_7_7,x14_9_7_11,x14_9_7_13,x14_9_7_14,x14_9_7_19,x14_9_7_21,x14_9_7_22,x14_9_7_25,x14_9_7_26,x14_9_7_28,Bool.true_and]
theorem x14_9_11_7 : Private.triples.all (test U bs 14 9 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_11_11 : Private.triples.all (test U bs 14 9 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_11_13 : Private.triples.all (test U bs 14 9 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_11_14 : Private.triples.all (test U bs 14 9 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_11_19 : Private.triples.all (test U bs 14 9 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_11_21 : Private.triples.all (test U bs 14 9 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_11_22 : Private.triples.all (test U bs 14 9 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_11_25 : Private.triples.all (test U bs 14 9 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_11_26 : Private.triples.all (test U bs 14 9 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_11_28 : Private.triples.all (test U bs 14 9 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_11_7,x14_9_11_11,x14_9_11_13,x14_9_11_14,x14_9_11_19,x14_9_11_21,x14_9_11_22,x14_9_11_25,x14_9_11_26,x14_9_11_28,Bool.true_and]
theorem x14_9_13_7 : Private.triples.all (test U bs 14 9 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_13_11 : Private.triples.all (test U bs 14 9 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_13_13 : Private.triples.all (test U bs 14 9 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_13_14 : Private.triples.all (test U bs 14 9 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_13_19 : Private.triples.all (test U bs 14 9 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_13_21 : Private.triples.all (test U bs 14 9 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_13_22 : Private.triples.all (test U bs 14 9 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_13_25 : Private.triples.all (test U bs 14 9 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_13_26 : Private.triples.all (test U bs 14 9 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_13_28 : Private.triples.all (test U bs 14 9 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_13_7,x14_9_13_11,x14_9_13_13,x14_9_13_14,x14_9_13_19,x14_9_13_21,x14_9_13_22,x14_9_13_25,x14_9_13_26,x14_9_13_28,Bool.true_and]
theorem x14_9_14_7 : Private.triples.all (test U bs 14 9 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_14_11 : Private.triples.all (test U bs 14 9 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_14_13 : Private.triples.all (test U bs 14 9 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_14_14 : Private.triples.all (test U bs 14 9 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_14_19 : Private.triples.all (test U bs 14 9 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_14_21 : Private.triples.all (test U bs 14 9 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_14_22 : Private.triples.all (test U bs 14 9 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_14_25 : Private.triples.all (test U bs 14 9 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_14_26 : Private.triples.all (test U bs 14 9 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_14_28 : Private.triples.all (test U bs 14 9 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_14_7,x14_9_14_11,x14_9_14_13,x14_9_14_14,x14_9_14_19,x14_9_14_21,x14_9_14_22,x14_9_14_25,x14_9_14_26,x14_9_14_28,Bool.true_and]
theorem x14_9_19_7 : Private.triples.all (test U bs 14 9 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_19_11 : Private.triples.all (test U bs 14 9 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_19_13 : Private.triples.all (test U bs 14 9 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_19_14 : Private.triples.all (test U bs 14 9 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_19_19 : Private.triples.all (test U bs 14 9 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_19_21 : Private.triples.all (test U bs 14 9 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_19_22 : Private.triples.all (test U bs 14 9 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_19_25 : Private.triples.all (test U bs 14 9 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_19_26 : Private.triples.all (test U bs 14 9 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_19_28 : Private.triples.all (test U bs 14 9 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_19_7,x14_9_19_11,x14_9_19_13,x14_9_19_14,x14_9_19_19,x14_9_19_21,x14_9_19_22,x14_9_19_25,x14_9_19_26,x14_9_19_28,Bool.true_and]
theorem x14_9_21_7 : Private.triples.all (test U bs 14 9 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_21_11 : Private.triples.all (test U bs 14 9 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_21_13 : Private.triples.all (test U bs 14 9 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_21_14 : Private.triples.all (test U bs 14 9 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_21_19 : Private.triples.all (test U bs 14 9 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_21_21 : Private.triples.all (test U bs 14 9 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_21_22 : Private.triples.all (test U bs 14 9 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_21_25 : Private.triples.all (test U bs 14 9 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_21_26 : Private.triples.all (test U bs 14 9 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_21_28 : Private.triples.all (test U bs 14 9 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_21_7,x14_9_21_11,x14_9_21_13,x14_9_21_14,x14_9_21_19,x14_9_21_21,x14_9_21_22,x14_9_21_25,x14_9_21_26,x14_9_21_28,Bool.true_and]
theorem x14_9_22_7 : Private.triples.all (test U bs 14 9 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_22_11 : Private.triples.all (test U bs 14 9 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_22_13 : Private.triples.all (test U bs 14 9 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_22_14 : Private.triples.all (test U bs 14 9 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_22_19 : Private.triples.all (test U bs 14 9 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_22_21 : Private.triples.all (test U bs 14 9 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_22_22 : Private.triples.all (test U bs 14 9 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_22_25 : Private.triples.all (test U bs 14 9 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_22_26 : Private.triples.all (test U bs 14 9 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_22_28 : Private.triples.all (test U bs 14 9 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_22_7,x14_9_22_11,x14_9_22_13,x14_9_22_14,x14_9_22_19,x14_9_22_21,x14_9_22_22,x14_9_22_25,x14_9_22_26,x14_9_22_28,Bool.true_and]
theorem x14_9_25_7 : Private.triples.all (test U bs 14 9 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_25_11 : Private.triples.all (test U bs 14 9 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_25_13 : Private.triples.all (test U bs 14 9 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_25_14 : Private.triples.all (test U bs 14 9 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_25_19 : Private.triples.all (test U bs 14 9 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_25_21 : Private.triples.all (test U bs 14 9 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_25_22 : Private.triples.all (test U bs 14 9 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_25_25 : Private.triples.all (test U bs 14 9 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_25_26 : Private.triples.all (test U bs 14 9 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_25_28 : Private.triples.all (test U bs 14 9 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_25_7,x14_9_25_11,x14_9_25_13,x14_9_25_14,x14_9_25_19,x14_9_25_21,x14_9_25_22,x14_9_25_25,x14_9_25_26,x14_9_25_28,Bool.true_and]
theorem x14_9_26_7 : Private.triples.all (test U bs 14 9 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_26_11 : Private.triples.all (test U bs 14 9 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_26_13 : Private.triples.all (test U bs 14 9 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_26_14 : Private.triples.all (test U bs 14 9 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_26_19 : Private.triples.all (test U bs 14 9 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_26_21 : Private.triples.all (test U bs 14 9 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_26_22 : Private.triples.all (test U bs 14 9 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_26_25 : Private.triples.all (test U bs 14 9 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_26_26 : Private.triples.all (test U bs 14 9 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_26_28 : Private.triples.all (test U bs 14 9 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_26_7,x14_9_26_11,x14_9_26_13,x14_9_26_14,x14_9_26_19,x14_9_26_21,x14_9_26_22,x14_9_26_25,x14_9_26_26,x14_9_26_28,Bool.true_and]
theorem x14_9_28_7 : Private.triples.all (test U bs 14 9 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_9_28_11 : Private.triples.all (test U bs 14 9 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_9_28_13 : Private.triples.all (test U bs 14 9 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_9_28_14 : Private.triples.all (test U bs 14 9 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_9_28_19 : Private.triples.all (test U bs 14 9 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_9_28_21 : Private.triples.all (test U bs 14 9 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_9_28_22 : Private.triples.all (test U bs 14 9 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_9_28_25 : Private.triples.all (test U bs 14 9 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_9_28_26 : Private.triples.all (test U bs 14 9 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_9_28_28 : Private.triples.all (test U bs 14 9 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_9_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 9 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 9 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_9_28_7,x14_9_28_11,x14_9_28_13,x14_9_28_14,x14_9_28_19,x14_9_28_21,x14_9_28_22,x14_9_28_25,x14_9_28_26,x14_9_28_28,Bool.true_and]
theorem z14_9 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 9 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 9 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_9_7,y14_9_11,y14_9_13,y14_9_14,y14_9_19,y14_9_21,y14_9_22,y14_9_25,y14_9_26,y14_9_28,Bool.true_and]
theorem x14_10_7_7 : Private.triples.all (test U bs 14 10 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_7_11 : Private.triples.all (test U bs 14 10 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_7_13 : Private.triples.all (test U bs 14 10 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_7_14 : Private.triples.all (test U bs 14 10 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_7_19 : Private.triples.all (test U bs 14 10 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_7_21 : Private.triples.all (test U bs 14 10 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_7_22 : Private.triples.all (test U bs 14 10 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_7_25 : Private.triples.all (test U bs 14 10 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_7_26 : Private.triples.all (test U bs 14 10 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_7_28 : Private.triples.all (test U bs 14 10 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_7_7,x14_10_7_11,x14_10_7_13,x14_10_7_14,x14_10_7_19,x14_10_7_21,x14_10_7_22,x14_10_7_25,x14_10_7_26,x14_10_7_28,Bool.true_and]
theorem x14_10_11_7 : Private.triples.all (test U bs 14 10 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_11_11 : Private.triples.all (test U bs 14 10 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_11_13 : Private.triples.all (test U bs 14 10 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_11_14 : Private.triples.all (test U bs 14 10 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_11_19 : Private.triples.all (test U bs 14 10 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_11_21 : Private.triples.all (test U bs 14 10 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_11_22 : Private.triples.all (test U bs 14 10 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_11_25 : Private.triples.all (test U bs 14 10 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_11_26 : Private.triples.all (test U bs 14 10 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_11_28 : Private.triples.all (test U bs 14 10 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_11_7,x14_10_11_11,x14_10_11_13,x14_10_11_14,x14_10_11_19,x14_10_11_21,x14_10_11_22,x14_10_11_25,x14_10_11_26,x14_10_11_28,Bool.true_and]
theorem x14_10_13_7 : Private.triples.all (test U bs 14 10 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_13_11 : Private.triples.all (test U bs 14 10 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_13_13 : Private.triples.all (test U bs 14 10 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_13_14 : Private.triples.all (test U bs 14 10 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_13_19 : Private.triples.all (test U bs 14 10 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_13_21 : Private.triples.all (test U bs 14 10 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_13_22 : Private.triples.all (test U bs 14 10 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_13_25 : Private.triples.all (test U bs 14 10 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_13_26 : Private.triples.all (test U bs 14 10 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_13_28 : Private.triples.all (test U bs 14 10 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_13_7,x14_10_13_11,x14_10_13_13,x14_10_13_14,x14_10_13_19,x14_10_13_21,x14_10_13_22,x14_10_13_25,x14_10_13_26,x14_10_13_28,Bool.true_and]
theorem x14_10_14_7 : Private.triples.all (test U bs 14 10 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_14_11 : Private.triples.all (test U bs 14 10 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_14_13 : Private.triples.all (test U bs 14 10 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_14_14 : Private.triples.all (test U bs 14 10 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_14_19 : Private.triples.all (test U bs 14 10 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_14_21 : Private.triples.all (test U bs 14 10 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_14_22 : Private.triples.all (test U bs 14 10 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_14_25 : Private.triples.all (test U bs 14 10 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_14_26 : Private.triples.all (test U bs 14 10 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_14_28 : Private.triples.all (test U bs 14 10 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_14_7,x14_10_14_11,x14_10_14_13,x14_10_14_14,x14_10_14_19,x14_10_14_21,x14_10_14_22,x14_10_14_25,x14_10_14_26,x14_10_14_28,Bool.true_and]
theorem x14_10_19_7 : Private.triples.all (test U bs 14 10 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_19_11 : Private.triples.all (test U bs 14 10 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_19_13 : Private.triples.all (test U bs 14 10 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_19_14 : Private.triples.all (test U bs 14 10 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_19_19 : Private.triples.all (test U bs 14 10 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_19_21 : Private.triples.all (test U bs 14 10 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_19_22 : Private.triples.all (test U bs 14 10 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_19_25 : Private.triples.all (test U bs 14 10 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_19_26 : Private.triples.all (test U bs 14 10 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_19_28 : Private.triples.all (test U bs 14 10 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_19_7,x14_10_19_11,x14_10_19_13,x14_10_19_14,x14_10_19_19,x14_10_19_21,x14_10_19_22,x14_10_19_25,x14_10_19_26,x14_10_19_28,Bool.true_and]
theorem x14_10_21_7 : Private.triples.all (test U bs 14 10 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_21_11 : Private.triples.all (test U bs 14 10 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_21_13 : Private.triples.all (test U bs 14 10 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_21_14 : Private.triples.all (test U bs 14 10 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_21_19 : Private.triples.all (test U bs 14 10 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_21_21 : Private.triples.all (test U bs 14 10 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_21_22 : Private.triples.all (test U bs 14 10 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_21_25 : Private.triples.all (test U bs 14 10 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_21_26 : Private.triples.all (test U bs 14 10 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_21_28 : Private.triples.all (test U bs 14 10 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_21_7,x14_10_21_11,x14_10_21_13,x14_10_21_14,x14_10_21_19,x14_10_21_21,x14_10_21_22,x14_10_21_25,x14_10_21_26,x14_10_21_28,Bool.true_and]
theorem x14_10_22_7 : Private.triples.all (test U bs 14 10 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_22_11 : Private.triples.all (test U bs 14 10 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_22_13 : Private.triples.all (test U bs 14 10 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_22_14 : Private.triples.all (test U bs 14 10 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_22_19 : Private.triples.all (test U bs 14 10 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_22_21 : Private.triples.all (test U bs 14 10 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_22_22 : Private.triples.all (test U bs 14 10 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_22_25 : Private.triples.all (test U bs 14 10 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_22_26 : Private.triples.all (test U bs 14 10 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_22_28 : Private.triples.all (test U bs 14 10 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_22_7,x14_10_22_11,x14_10_22_13,x14_10_22_14,x14_10_22_19,x14_10_22_21,x14_10_22_22,x14_10_22_25,x14_10_22_26,x14_10_22_28,Bool.true_and]
theorem x14_10_25_7 : Private.triples.all (test U bs 14 10 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_25_11 : Private.triples.all (test U bs 14 10 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_25_13 : Private.triples.all (test U bs 14 10 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_25_14 : Private.triples.all (test U bs 14 10 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_25_19 : Private.triples.all (test U bs 14 10 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_25_21 : Private.triples.all (test U bs 14 10 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_25_22 : Private.triples.all (test U bs 14 10 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_25_25 : Private.triples.all (test U bs 14 10 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_25_26 : Private.triples.all (test U bs 14 10 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_25_28 : Private.triples.all (test U bs 14 10 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_25_7,x14_10_25_11,x14_10_25_13,x14_10_25_14,x14_10_25_19,x14_10_25_21,x14_10_25_22,x14_10_25_25,x14_10_25_26,x14_10_25_28,Bool.true_and]
theorem x14_10_26_7 : Private.triples.all (test U bs 14 10 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_26_11 : Private.triples.all (test U bs 14 10 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_26_13 : Private.triples.all (test U bs 14 10 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_26_14 : Private.triples.all (test U bs 14 10 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_26_19 : Private.triples.all (test U bs 14 10 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_26_21 : Private.triples.all (test U bs 14 10 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_26_22 : Private.triples.all (test U bs 14 10 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_26_25 : Private.triples.all (test U bs 14 10 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_26_26 : Private.triples.all (test U bs 14 10 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_26_28 : Private.triples.all (test U bs 14 10 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_26_7,x14_10_26_11,x14_10_26_13,x14_10_26_14,x14_10_26_19,x14_10_26_21,x14_10_26_22,x14_10_26_25,x14_10_26_26,x14_10_26_28,Bool.true_and]
theorem x14_10_28_7 : Private.triples.all (test U bs 14 10 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_10_28_11 : Private.triples.all (test U bs 14 10 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_10_28_13 : Private.triples.all (test U bs 14 10 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_10_28_14 : Private.triples.all (test U bs 14 10 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_10_28_19 : Private.triples.all (test U bs 14 10 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_10_28_21 : Private.triples.all (test U bs 14 10 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_10_28_22 : Private.triples.all (test U bs 14 10 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_10_28_25 : Private.triples.all (test U bs 14 10 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_10_28_26 : Private.triples.all (test U bs 14 10 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_10_28_28 : Private.triples.all (test U bs 14 10 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_10_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 10 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 10 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_10_28_7,x14_10_28_11,x14_10_28_13,x14_10_28_14,x14_10_28_19,x14_10_28_21,x14_10_28_22,x14_10_28_25,x14_10_28_26,x14_10_28_28,Bool.true_and]
theorem z14_10 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 10 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 10 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_10_7,y14_10_11,y14_10_13,y14_10_14,y14_10_19,y14_10_21,y14_10_22,y14_10_25,y14_10_26,y14_10_28,Bool.true_and]
theorem x14_12_7_7 : Private.triples.all (test U bs 14 12 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_7_11 : Private.triples.all (test U bs 14 12 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_7_13 : Private.triples.all (test U bs 14 12 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_7_14 : Private.triples.all (test U bs 14 12 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_7_19 : Private.triples.all (test U bs 14 12 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_7_21 : Private.triples.all (test U bs 14 12 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_7_22 : Private.triples.all (test U bs 14 12 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_7_25 : Private.triples.all (test U bs 14 12 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_7_26 : Private.triples.all (test U bs 14 12 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_7_28 : Private.triples.all (test U bs 14 12 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_7_7,x14_12_7_11,x14_12_7_13,x14_12_7_14,x14_12_7_19,x14_12_7_21,x14_12_7_22,x14_12_7_25,x14_12_7_26,x14_12_7_28,Bool.true_and]
theorem x14_12_11_7 : Private.triples.all (test U bs 14 12 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_11_11 : Private.triples.all (test U bs 14 12 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_11_13 : Private.triples.all (test U bs 14 12 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_11_14 : Private.triples.all (test U bs 14 12 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_11_19 : Private.triples.all (test U bs 14 12 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_11_21 : Private.triples.all (test U bs 14 12 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_11_22 : Private.triples.all (test U bs 14 12 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_11_25 : Private.triples.all (test U bs 14 12 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_11_26 : Private.triples.all (test U bs 14 12 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_11_28 : Private.triples.all (test U bs 14 12 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_11_7,x14_12_11_11,x14_12_11_13,x14_12_11_14,x14_12_11_19,x14_12_11_21,x14_12_11_22,x14_12_11_25,x14_12_11_26,x14_12_11_28,Bool.true_and]
theorem x14_12_13_7 : Private.triples.all (test U bs 14 12 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_13_11 : Private.triples.all (test U bs 14 12 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_13_13 : Private.triples.all (test U bs 14 12 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_13_14 : Private.triples.all (test U bs 14 12 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_13_19 : Private.triples.all (test U bs 14 12 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_13_21 : Private.triples.all (test U bs 14 12 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_13_22 : Private.triples.all (test U bs 14 12 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_13_25 : Private.triples.all (test U bs 14 12 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_13_26 : Private.triples.all (test U bs 14 12 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_13_28 : Private.triples.all (test U bs 14 12 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_13_7,x14_12_13_11,x14_12_13_13,x14_12_13_14,x14_12_13_19,x14_12_13_21,x14_12_13_22,x14_12_13_25,x14_12_13_26,x14_12_13_28,Bool.true_and]
theorem x14_12_14_7 : Private.triples.all (test U bs 14 12 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_14_11 : Private.triples.all (test U bs 14 12 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_14_13 : Private.triples.all (test U bs 14 12 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_14_14 : Private.triples.all (test U bs 14 12 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_14_19 : Private.triples.all (test U bs 14 12 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_14_21 : Private.triples.all (test U bs 14 12 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_14_22 : Private.triples.all (test U bs 14 12 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_14_25 : Private.triples.all (test U bs 14 12 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_14_26 : Private.triples.all (test U bs 14 12 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_14_28 : Private.triples.all (test U bs 14 12 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_14_7,x14_12_14_11,x14_12_14_13,x14_12_14_14,x14_12_14_19,x14_12_14_21,x14_12_14_22,x14_12_14_25,x14_12_14_26,x14_12_14_28,Bool.true_and]
theorem x14_12_19_7 : Private.triples.all (test U bs 14 12 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_19_11 : Private.triples.all (test U bs 14 12 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_19_13 : Private.triples.all (test U bs 14 12 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_19_14 : Private.triples.all (test U bs 14 12 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_19_19 : Private.triples.all (test U bs 14 12 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_19_21 : Private.triples.all (test U bs 14 12 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_19_22 : Private.triples.all (test U bs 14 12 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_19_25 : Private.triples.all (test U bs 14 12 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_19_26 : Private.triples.all (test U bs 14 12 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_19_28 : Private.triples.all (test U bs 14 12 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_19_7,x14_12_19_11,x14_12_19_13,x14_12_19_14,x14_12_19_19,x14_12_19_21,x14_12_19_22,x14_12_19_25,x14_12_19_26,x14_12_19_28,Bool.true_and]
theorem x14_12_21_7 : Private.triples.all (test U bs 14 12 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_21_11 : Private.triples.all (test U bs 14 12 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_21_13 : Private.triples.all (test U bs 14 12 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_21_14 : Private.triples.all (test U bs 14 12 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_21_19 : Private.triples.all (test U bs 14 12 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_21_21 : Private.triples.all (test U bs 14 12 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_21_22 : Private.triples.all (test U bs 14 12 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_21_25 : Private.triples.all (test U bs 14 12 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_21_26 : Private.triples.all (test U bs 14 12 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_21_28 : Private.triples.all (test U bs 14 12 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_21_7,x14_12_21_11,x14_12_21_13,x14_12_21_14,x14_12_21_19,x14_12_21_21,x14_12_21_22,x14_12_21_25,x14_12_21_26,x14_12_21_28,Bool.true_and]
theorem x14_12_22_7 : Private.triples.all (test U bs 14 12 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_22_11 : Private.triples.all (test U bs 14 12 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_22_13 : Private.triples.all (test U bs 14 12 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_22_14 : Private.triples.all (test U bs 14 12 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_22_19 : Private.triples.all (test U bs 14 12 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_22_21 : Private.triples.all (test U bs 14 12 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_22_22 : Private.triples.all (test U bs 14 12 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_22_25 : Private.triples.all (test U bs 14 12 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_22_26 : Private.triples.all (test U bs 14 12 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_22_28 : Private.triples.all (test U bs 14 12 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_22_7,x14_12_22_11,x14_12_22_13,x14_12_22_14,x14_12_22_19,x14_12_22_21,x14_12_22_22,x14_12_22_25,x14_12_22_26,x14_12_22_28,Bool.true_and]
theorem x14_12_25_7 : Private.triples.all (test U bs 14 12 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_25_11 : Private.triples.all (test U bs 14 12 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_25_13 : Private.triples.all (test U bs 14 12 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_25_14 : Private.triples.all (test U bs 14 12 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_25_19 : Private.triples.all (test U bs 14 12 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_25_21 : Private.triples.all (test U bs 14 12 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_25_22 : Private.triples.all (test U bs 14 12 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_25_25 : Private.triples.all (test U bs 14 12 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_25_26 : Private.triples.all (test U bs 14 12 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_25_28 : Private.triples.all (test U bs 14 12 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_25_7,x14_12_25_11,x14_12_25_13,x14_12_25_14,x14_12_25_19,x14_12_25_21,x14_12_25_22,x14_12_25_25,x14_12_25_26,x14_12_25_28,Bool.true_and]
theorem x14_12_26_7 : Private.triples.all (test U bs 14 12 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_26_11 : Private.triples.all (test U bs 14 12 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_26_13 : Private.triples.all (test U bs 14 12 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_26_14 : Private.triples.all (test U bs 14 12 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_26_19 : Private.triples.all (test U bs 14 12 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_26_21 : Private.triples.all (test U bs 14 12 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_26_22 : Private.triples.all (test U bs 14 12 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_26_25 : Private.triples.all (test U bs 14 12 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_26_26 : Private.triples.all (test U bs 14 12 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_26_28 : Private.triples.all (test U bs 14 12 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_26_7,x14_12_26_11,x14_12_26_13,x14_12_26_14,x14_12_26_19,x14_12_26_21,x14_12_26_22,x14_12_26_25,x14_12_26_26,x14_12_26_28,Bool.true_and]
theorem x14_12_28_7 : Private.triples.all (test U bs 14 12 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_12_28_11 : Private.triples.all (test U bs 14 12 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_12_28_13 : Private.triples.all (test U bs 14 12 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_12_28_14 : Private.triples.all (test U bs 14 12 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_12_28_19 : Private.triples.all (test U bs 14 12 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_12_28_21 : Private.triples.all (test U bs 14 12 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_12_28_22 : Private.triples.all (test U bs 14 12 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_12_28_25 : Private.triples.all (test U bs 14 12 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_12_28_26 : Private.triples.all (test U bs 14 12 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_12_28_28 : Private.triples.all (test U bs 14 12 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_12_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 12 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 12 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_12_28_7,x14_12_28_11,x14_12_28_13,x14_12_28_14,x14_12_28_19,x14_12_28_21,x14_12_28_22,x14_12_28_25,x14_12_28_26,x14_12_28_28,Bool.true_and]
theorem z14_12 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 12 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 12 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_12_7,y14_12_11,y14_12_13,y14_12_14,y14_12_19,y14_12_21,y14_12_22,y14_12_25,y14_12_26,y14_12_28,Bool.true_and]
theorem x14_17_7_7 : Private.triples.all (test U bs 14 17 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_7_11 : Private.triples.all (test U bs 14 17 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_7_13 : Private.triples.all (test U bs 14 17 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_7_14 : Private.triples.all (test U bs 14 17 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_7_19 : Private.triples.all (test U bs 14 17 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_7_21 : Private.triples.all (test U bs 14 17 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_7_22 : Private.triples.all (test U bs 14 17 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_7_25 : Private.triples.all (test U bs 14 17 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_7_26 : Private.triples.all (test U bs 14 17 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_7_28 : Private.triples.all (test U bs 14 17 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_7_7,x14_17_7_11,x14_17_7_13,x14_17_7_14,x14_17_7_19,x14_17_7_21,x14_17_7_22,x14_17_7_25,x14_17_7_26,x14_17_7_28,Bool.true_and]
theorem x14_17_11_7 : Private.triples.all (test U bs 14 17 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_11_11 : Private.triples.all (test U bs 14 17 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_11_13 : Private.triples.all (test U bs 14 17 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_11_14 : Private.triples.all (test U bs 14 17 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_11_19 : Private.triples.all (test U bs 14 17 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_11_21 : Private.triples.all (test U bs 14 17 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_11_22 : Private.triples.all (test U bs 14 17 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_11_25 : Private.triples.all (test U bs 14 17 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_11_26 : Private.triples.all (test U bs 14 17 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_11_28 : Private.triples.all (test U bs 14 17 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_11_7,x14_17_11_11,x14_17_11_13,x14_17_11_14,x14_17_11_19,x14_17_11_21,x14_17_11_22,x14_17_11_25,x14_17_11_26,x14_17_11_28,Bool.true_and]
theorem x14_17_13_7 : Private.triples.all (test U bs 14 17 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_13_11 : Private.triples.all (test U bs 14 17 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_13_13 : Private.triples.all (test U bs 14 17 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_13_14 : Private.triples.all (test U bs 14 17 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_13_19 : Private.triples.all (test U bs 14 17 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_13_21 : Private.triples.all (test U bs 14 17 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_13_22 : Private.triples.all (test U bs 14 17 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_13_25 : Private.triples.all (test U bs 14 17 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_13_26 : Private.triples.all (test U bs 14 17 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_13_28 : Private.triples.all (test U bs 14 17 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_13_7,x14_17_13_11,x14_17_13_13,x14_17_13_14,x14_17_13_19,x14_17_13_21,x14_17_13_22,x14_17_13_25,x14_17_13_26,x14_17_13_28,Bool.true_and]
theorem x14_17_14_7 : Private.triples.all (test U bs 14 17 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_14_11 : Private.triples.all (test U bs 14 17 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_14_13 : Private.triples.all (test U bs 14 17 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_14_14 : Private.triples.all (test U bs 14 17 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_14_19 : Private.triples.all (test U bs 14 17 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_14_21 : Private.triples.all (test U bs 14 17 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_14_22 : Private.triples.all (test U bs 14 17 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_14_25 : Private.triples.all (test U bs 14 17 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_14_26 : Private.triples.all (test U bs 14 17 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_14_28 : Private.triples.all (test U bs 14 17 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_14_7,x14_17_14_11,x14_17_14_13,x14_17_14_14,x14_17_14_19,x14_17_14_21,x14_17_14_22,x14_17_14_25,x14_17_14_26,x14_17_14_28,Bool.true_and]
theorem x14_17_19_7 : Private.triples.all (test U bs 14 17 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_19_11 : Private.triples.all (test U bs 14 17 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_19_13 : Private.triples.all (test U bs 14 17 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_19_14 : Private.triples.all (test U bs 14 17 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_19_19 : Private.triples.all (test U bs 14 17 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_19_21 : Private.triples.all (test U bs 14 17 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_19_22 : Private.triples.all (test U bs 14 17 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_19_25 : Private.triples.all (test U bs 14 17 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_19_26 : Private.triples.all (test U bs 14 17 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_19_28 : Private.triples.all (test U bs 14 17 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_19_7,x14_17_19_11,x14_17_19_13,x14_17_19_14,x14_17_19_19,x14_17_19_21,x14_17_19_22,x14_17_19_25,x14_17_19_26,x14_17_19_28,Bool.true_and]
theorem x14_17_21_7 : Private.triples.all (test U bs 14 17 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_21_11 : Private.triples.all (test U bs 14 17 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_21_13 : Private.triples.all (test U bs 14 17 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_21_14 : Private.triples.all (test U bs 14 17 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_21_19 : Private.triples.all (test U bs 14 17 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_21_21 : Private.triples.all (test U bs 14 17 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_21_22 : Private.triples.all (test U bs 14 17 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_21_25 : Private.triples.all (test U bs 14 17 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_21_26 : Private.triples.all (test U bs 14 17 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_21_28 : Private.triples.all (test U bs 14 17 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_21_7,x14_17_21_11,x14_17_21_13,x14_17_21_14,x14_17_21_19,x14_17_21_21,x14_17_21_22,x14_17_21_25,x14_17_21_26,x14_17_21_28,Bool.true_and]
theorem x14_17_22_7 : Private.triples.all (test U bs 14 17 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_22_11 : Private.triples.all (test U bs 14 17 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_22_13 : Private.triples.all (test U bs 14 17 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_22_14 : Private.triples.all (test U bs 14 17 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_22_19 : Private.triples.all (test U bs 14 17 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_22_21 : Private.triples.all (test U bs 14 17 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_22_22 : Private.triples.all (test U bs 14 17 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_22_25 : Private.triples.all (test U bs 14 17 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_22_26 : Private.triples.all (test U bs 14 17 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_22_28 : Private.triples.all (test U bs 14 17 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_22_7,x14_17_22_11,x14_17_22_13,x14_17_22_14,x14_17_22_19,x14_17_22_21,x14_17_22_22,x14_17_22_25,x14_17_22_26,x14_17_22_28,Bool.true_and]
theorem x14_17_25_7 : Private.triples.all (test U bs 14 17 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_25_11 : Private.triples.all (test U bs 14 17 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_25_13 : Private.triples.all (test U bs 14 17 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_25_14 : Private.triples.all (test U bs 14 17 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_25_19 : Private.triples.all (test U bs 14 17 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_25_21 : Private.triples.all (test U bs 14 17 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_25_22 : Private.triples.all (test U bs 14 17 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_25_25 : Private.triples.all (test U bs 14 17 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_25_26 : Private.triples.all (test U bs 14 17 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_25_28 : Private.triples.all (test U bs 14 17 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_25_7,x14_17_25_11,x14_17_25_13,x14_17_25_14,x14_17_25_19,x14_17_25_21,x14_17_25_22,x14_17_25_25,x14_17_25_26,x14_17_25_28,Bool.true_and]
theorem x14_17_26_7 : Private.triples.all (test U bs 14 17 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_26_11 : Private.triples.all (test U bs 14 17 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_26_13 : Private.triples.all (test U bs 14 17 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_26_14 : Private.triples.all (test U bs 14 17 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_26_19 : Private.triples.all (test U bs 14 17 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_26_21 : Private.triples.all (test U bs 14 17 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_26_22 : Private.triples.all (test U bs 14 17 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_26_25 : Private.triples.all (test U bs 14 17 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_26_26 : Private.triples.all (test U bs 14 17 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_26_28 : Private.triples.all (test U bs 14 17 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_26_7,x14_17_26_11,x14_17_26_13,x14_17_26_14,x14_17_26_19,x14_17_26_21,x14_17_26_22,x14_17_26_25,x14_17_26_26,x14_17_26_28,Bool.true_and]
theorem x14_17_28_7 : Private.triples.all (test U bs 14 17 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_17_28_11 : Private.triples.all (test U bs 14 17 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_17_28_13 : Private.triples.all (test U bs 14 17 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_17_28_14 : Private.triples.all (test U bs 14 17 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_17_28_19 : Private.triples.all (test U bs 14 17 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_17_28_21 : Private.triples.all (test U bs 14 17 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_17_28_22 : Private.triples.all (test U bs 14 17 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_17_28_25 : Private.triples.all (test U bs 14 17 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_17_28_26 : Private.triples.all (test U bs 14 17 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_17_28_28 : Private.triples.all (test U bs 14 17 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_17_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 17 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 17 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_17_28_7,x14_17_28_11,x14_17_28_13,x14_17_28_14,x14_17_28_19,x14_17_28_21,x14_17_28_22,x14_17_28_25,x14_17_28_26,x14_17_28_28,Bool.true_and]
theorem z14_17 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 17 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 17 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_17_7,y14_17_11,y14_17_13,y14_17_14,y14_17_19,y14_17_21,y14_17_22,y14_17_25,y14_17_26,y14_17_28,Bool.true_and]
theorem x14_18_7_7 : Private.triples.all (test U bs 14 18 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_7_11 : Private.triples.all (test U bs 14 18 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_7_13 : Private.triples.all (test U bs 14 18 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_7_14 : Private.triples.all (test U bs 14 18 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_7_19 : Private.triples.all (test U bs 14 18 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_7_21 : Private.triples.all (test U bs 14 18 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_7_22 : Private.triples.all (test U bs 14 18 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_7_25 : Private.triples.all (test U bs 14 18 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_7_26 : Private.triples.all (test U bs 14 18 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_7_28 : Private.triples.all (test U bs 14 18 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_7_7,x14_18_7_11,x14_18_7_13,x14_18_7_14,x14_18_7_19,x14_18_7_21,x14_18_7_22,x14_18_7_25,x14_18_7_26,x14_18_7_28,Bool.true_and]
theorem x14_18_11_7 : Private.triples.all (test U bs 14 18 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_11_11 : Private.triples.all (test U bs 14 18 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_11_13 : Private.triples.all (test U bs 14 18 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_11_14 : Private.triples.all (test U bs 14 18 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_11_19 : Private.triples.all (test U bs 14 18 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_11_21 : Private.triples.all (test U bs 14 18 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_11_22 : Private.triples.all (test U bs 14 18 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_11_25 : Private.triples.all (test U bs 14 18 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_11_26 : Private.triples.all (test U bs 14 18 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_11_28 : Private.triples.all (test U bs 14 18 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_11_7,x14_18_11_11,x14_18_11_13,x14_18_11_14,x14_18_11_19,x14_18_11_21,x14_18_11_22,x14_18_11_25,x14_18_11_26,x14_18_11_28,Bool.true_and]
theorem x14_18_13_7 : Private.triples.all (test U bs 14 18 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_13_11 : Private.triples.all (test U bs 14 18 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_13_13 : Private.triples.all (test U bs 14 18 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_13_14 : Private.triples.all (test U bs 14 18 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_13_19 : Private.triples.all (test U bs 14 18 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_13_21 : Private.triples.all (test U bs 14 18 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_13_22 : Private.triples.all (test U bs 14 18 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_13_25 : Private.triples.all (test U bs 14 18 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_13_26 : Private.triples.all (test U bs 14 18 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_13_28 : Private.triples.all (test U bs 14 18 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_13_7,x14_18_13_11,x14_18_13_13,x14_18_13_14,x14_18_13_19,x14_18_13_21,x14_18_13_22,x14_18_13_25,x14_18_13_26,x14_18_13_28,Bool.true_and]
theorem x14_18_14_7 : Private.triples.all (test U bs 14 18 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_14_11 : Private.triples.all (test U bs 14 18 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_14_13 : Private.triples.all (test U bs 14 18 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_14_14 : Private.triples.all (test U bs 14 18 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_14_19 : Private.triples.all (test U bs 14 18 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_14_21 : Private.triples.all (test U bs 14 18 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_14_22 : Private.triples.all (test U bs 14 18 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_14_25 : Private.triples.all (test U bs 14 18 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_14_26 : Private.triples.all (test U bs 14 18 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_14_28 : Private.triples.all (test U bs 14 18 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_14_7,x14_18_14_11,x14_18_14_13,x14_18_14_14,x14_18_14_19,x14_18_14_21,x14_18_14_22,x14_18_14_25,x14_18_14_26,x14_18_14_28,Bool.true_and]
theorem x14_18_19_7 : Private.triples.all (test U bs 14 18 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_19_11 : Private.triples.all (test U bs 14 18 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_19_13 : Private.triples.all (test U bs 14 18 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_19_14 : Private.triples.all (test U bs 14 18 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_19_19 : Private.triples.all (test U bs 14 18 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_19_21 : Private.triples.all (test U bs 14 18 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_19_22 : Private.triples.all (test U bs 14 18 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_19_25 : Private.triples.all (test U bs 14 18 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_19_26 : Private.triples.all (test U bs 14 18 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_19_28 : Private.triples.all (test U bs 14 18 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_19_7,x14_18_19_11,x14_18_19_13,x14_18_19_14,x14_18_19_19,x14_18_19_21,x14_18_19_22,x14_18_19_25,x14_18_19_26,x14_18_19_28,Bool.true_and]
theorem x14_18_21_7 : Private.triples.all (test U bs 14 18 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_21_11 : Private.triples.all (test U bs 14 18 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_21_13 : Private.triples.all (test U bs 14 18 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_21_14 : Private.triples.all (test U bs 14 18 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_21_19 : Private.triples.all (test U bs 14 18 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_21_21 : Private.triples.all (test U bs 14 18 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_21_22 : Private.triples.all (test U bs 14 18 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_21_25 : Private.triples.all (test U bs 14 18 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_21_26 : Private.triples.all (test U bs 14 18 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_21_28 : Private.triples.all (test U bs 14 18 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_21_7,x14_18_21_11,x14_18_21_13,x14_18_21_14,x14_18_21_19,x14_18_21_21,x14_18_21_22,x14_18_21_25,x14_18_21_26,x14_18_21_28,Bool.true_and]
theorem x14_18_22_7 : Private.triples.all (test U bs 14 18 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_22_11 : Private.triples.all (test U bs 14 18 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_22_13 : Private.triples.all (test U bs 14 18 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_22_14 : Private.triples.all (test U bs 14 18 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_22_19 : Private.triples.all (test U bs 14 18 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_22_21 : Private.triples.all (test U bs 14 18 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_22_22 : Private.triples.all (test U bs 14 18 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_22_25 : Private.triples.all (test U bs 14 18 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_22_26 : Private.triples.all (test U bs 14 18 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_22_28 : Private.triples.all (test U bs 14 18 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_22_7,x14_18_22_11,x14_18_22_13,x14_18_22_14,x14_18_22_19,x14_18_22_21,x14_18_22_22,x14_18_22_25,x14_18_22_26,x14_18_22_28,Bool.true_and]
theorem x14_18_25_7 : Private.triples.all (test U bs 14 18 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_25_11 : Private.triples.all (test U bs 14 18 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_25_13 : Private.triples.all (test U bs 14 18 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_25_14 : Private.triples.all (test U bs 14 18 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_25_19 : Private.triples.all (test U bs 14 18 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_25_21 : Private.triples.all (test U bs 14 18 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_25_22 : Private.triples.all (test U bs 14 18 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_25_25 : Private.triples.all (test U bs 14 18 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_25_26 : Private.triples.all (test U bs 14 18 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_25_28 : Private.triples.all (test U bs 14 18 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_25_7,x14_18_25_11,x14_18_25_13,x14_18_25_14,x14_18_25_19,x14_18_25_21,x14_18_25_22,x14_18_25_25,x14_18_25_26,x14_18_25_28,Bool.true_and]
theorem x14_18_26_7 : Private.triples.all (test U bs 14 18 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_26_11 : Private.triples.all (test U bs 14 18 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_26_13 : Private.triples.all (test U bs 14 18 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_26_14 : Private.triples.all (test U bs 14 18 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_26_19 : Private.triples.all (test U bs 14 18 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_26_21 : Private.triples.all (test U bs 14 18 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_26_22 : Private.triples.all (test U bs 14 18 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_26_25 : Private.triples.all (test U bs 14 18 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_26_26 : Private.triples.all (test U bs 14 18 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_26_28 : Private.triples.all (test U bs 14 18 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_26_7,x14_18_26_11,x14_18_26_13,x14_18_26_14,x14_18_26_19,x14_18_26_21,x14_18_26_22,x14_18_26_25,x14_18_26_26,x14_18_26_28,Bool.true_and]
theorem x14_18_28_7 : Private.triples.all (test U bs 14 18 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_18_28_11 : Private.triples.all (test U bs 14 18 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_18_28_13 : Private.triples.all (test U bs 14 18 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_18_28_14 : Private.triples.all (test U bs 14 18 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_18_28_19 : Private.triples.all (test U bs 14 18 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_18_28_21 : Private.triples.all (test U bs 14 18 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_18_28_22 : Private.triples.all (test U bs 14 18 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_18_28_25 : Private.triples.all (test U bs 14 18 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_18_28_26 : Private.triples.all (test U bs 14 18 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_18_28_28 : Private.triples.all (test U bs 14 18 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_18_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 18 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 18 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_18_28_7,x14_18_28_11,x14_18_28_13,x14_18_28_14,x14_18_28_19,x14_18_28_21,x14_18_28_22,x14_18_28_25,x14_18_28_26,x14_18_28_28,Bool.true_and]
theorem z14_18 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 18 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 18 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_18_7,y14_18_11,y14_18_13,y14_18_14,y14_18_19,y14_18_21,y14_18_22,y14_18_25,y14_18_26,y14_18_28,Bool.true_and]
theorem x14_20_7_7 : Private.triples.all (test U bs 14 20 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_7_11 : Private.triples.all (test U bs 14 20 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_7_13 : Private.triples.all (test U bs 14 20 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_7_14 : Private.triples.all (test U bs 14 20 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_7_19 : Private.triples.all (test U bs 14 20 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_7_21 : Private.triples.all (test U bs 14 20 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_7_22 : Private.triples.all (test U bs 14 20 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_7_25 : Private.triples.all (test U bs 14 20 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_7_26 : Private.triples.all (test U bs 14 20 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_7_28 : Private.triples.all (test U bs 14 20 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_7_7,x14_20_7_11,x14_20_7_13,x14_20_7_14,x14_20_7_19,x14_20_7_21,x14_20_7_22,x14_20_7_25,x14_20_7_26,x14_20_7_28,Bool.true_and]
theorem x14_20_11_7 : Private.triples.all (test U bs 14 20 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_11_11 : Private.triples.all (test U bs 14 20 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_11_13 : Private.triples.all (test U bs 14 20 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_11_14 : Private.triples.all (test U bs 14 20 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_11_19 : Private.triples.all (test U bs 14 20 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_11_21 : Private.triples.all (test U bs 14 20 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_11_22 : Private.triples.all (test U bs 14 20 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_11_25 : Private.triples.all (test U bs 14 20 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_11_26 : Private.triples.all (test U bs 14 20 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_11_28 : Private.triples.all (test U bs 14 20 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_11_7,x14_20_11_11,x14_20_11_13,x14_20_11_14,x14_20_11_19,x14_20_11_21,x14_20_11_22,x14_20_11_25,x14_20_11_26,x14_20_11_28,Bool.true_and]
theorem x14_20_13_7 : Private.triples.all (test U bs 14 20 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_13_11 : Private.triples.all (test U bs 14 20 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_13_13 : Private.triples.all (test U bs 14 20 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_13_14 : Private.triples.all (test U bs 14 20 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_13_19 : Private.triples.all (test U bs 14 20 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_13_21 : Private.triples.all (test U bs 14 20 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_13_22 : Private.triples.all (test U bs 14 20 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_13_25 : Private.triples.all (test U bs 14 20 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_13_26 : Private.triples.all (test U bs 14 20 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_13_28 : Private.triples.all (test U bs 14 20 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_13_7,x14_20_13_11,x14_20_13_13,x14_20_13_14,x14_20_13_19,x14_20_13_21,x14_20_13_22,x14_20_13_25,x14_20_13_26,x14_20_13_28,Bool.true_and]
theorem x14_20_14_7 : Private.triples.all (test U bs 14 20 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_14_11 : Private.triples.all (test U bs 14 20 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_14_13 : Private.triples.all (test U bs 14 20 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_14_14 : Private.triples.all (test U bs 14 20 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_14_19 : Private.triples.all (test U bs 14 20 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_14_21 : Private.triples.all (test U bs 14 20 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_14_22 : Private.triples.all (test U bs 14 20 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_14_25 : Private.triples.all (test U bs 14 20 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_14_26 : Private.triples.all (test U bs 14 20 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_14_28 : Private.triples.all (test U bs 14 20 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_14_7,x14_20_14_11,x14_20_14_13,x14_20_14_14,x14_20_14_19,x14_20_14_21,x14_20_14_22,x14_20_14_25,x14_20_14_26,x14_20_14_28,Bool.true_and]
theorem x14_20_19_7 : Private.triples.all (test U bs 14 20 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_19_11 : Private.triples.all (test U bs 14 20 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_19_13 : Private.triples.all (test U bs 14 20 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_19_14 : Private.triples.all (test U bs 14 20 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_19_19 : Private.triples.all (test U bs 14 20 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_19_21 : Private.triples.all (test U bs 14 20 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_19_22 : Private.triples.all (test U bs 14 20 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_19_25 : Private.triples.all (test U bs 14 20 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_19_26 : Private.triples.all (test U bs 14 20 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_19_28 : Private.triples.all (test U bs 14 20 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_19_7,x14_20_19_11,x14_20_19_13,x14_20_19_14,x14_20_19_19,x14_20_19_21,x14_20_19_22,x14_20_19_25,x14_20_19_26,x14_20_19_28,Bool.true_and]
theorem x14_20_21_7 : Private.triples.all (test U bs 14 20 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_21_11 : Private.triples.all (test U bs 14 20 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_21_13 : Private.triples.all (test U bs 14 20 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_21_14 : Private.triples.all (test U bs 14 20 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_21_19 : Private.triples.all (test U bs 14 20 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_21_21 : Private.triples.all (test U bs 14 20 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_21_22 : Private.triples.all (test U bs 14 20 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_21_25 : Private.triples.all (test U bs 14 20 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_21_26 : Private.triples.all (test U bs 14 20 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_21_28 : Private.triples.all (test U bs 14 20 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_21_7,x14_20_21_11,x14_20_21_13,x14_20_21_14,x14_20_21_19,x14_20_21_21,x14_20_21_22,x14_20_21_25,x14_20_21_26,x14_20_21_28,Bool.true_and]
theorem x14_20_22_7 : Private.triples.all (test U bs 14 20 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_22_11 : Private.triples.all (test U bs 14 20 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_22_13 : Private.triples.all (test U bs 14 20 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_22_14 : Private.triples.all (test U bs 14 20 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_22_19 : Private.triples.all (test U bs 14 20 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_22_21 : Private.triples.all (test U bs 14 20 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_22_22 : Private.triples.all (test U bs 14 20 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_22_25 : Private.triples.all (test U bs 14 20 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_22_26 : Private.triples.all (test U bs 14 20 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_22_28 : Private.triples.all (test U bs 14 20 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_22_7,x14_20_22_11,x14_20_22_13,x14_20_22_14,x14_20_22_19,x14_20_22_21,x14_20_22_22,x14_20_22_25,x14_20_22_26,x14_20_22_28,Bool.true_and]
theorem x14_20_25_7 : Private.triples.all (test U bs 14 20 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_25_11 : Private.triples.all (test U bs 14 20 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_25_13 : Private.triples.all (test U bs 14 20 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_25_14 : Private.triples.all (test U bs 14 20 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_25_19 : Private.triples.all (test U bs 14 20 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_25_21 : Private.triples.all (test U bs 14 20 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_25_22 : Private.triples.all (test U bs 14 20 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_25_25 : Private.triples.all (test U bs 14 20 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_25_26 : Private.triples.all (test U bs 14 20 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_25_28 : Private.triples.all (test U bs 14 20 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_25_7,x14_20_25_11,x14_20_25_13,x14_20_25_14,x14_20_25_19,x14_20_25_21,x14_20_25_22,x14_20_25_25,x14_20_25_26,x14_20_25_28,Bool.true_and]
theorem x14_20_26_7 : Private.triples.all (test U bs 14 20 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_26_11 : Private.triples.all (test U bs 14 20 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_26_13 : Private.triples.all (test U bs 14 20 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_26_14 : Private.triples.all (test U bs 14 20 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_26_19 : Private.triples.all (test U bs 14 20 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_26_21 : Private.triples.all (test U bs 14 20 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_26_22 : Private.triples.all (test U bs 14 20 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_26_25 : Private.triples.all (test U bs 14 20 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_26_26 : Private.triples.all (test U bs 14 20 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_26_28 : Private.triples.all (test U bs 14 20 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_26_7,x14_20_26_11,x14_20_26_13,x14_20_26_14,x14_20_26_19,x14_20_26_21,x14_20_26_22,x14_20_26_25,x14_20_26_26,x14_20_26_28,Bool.true_and]
theorem x14_20_28_7 : Private.triples.all (test U bs 14 20 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_20_28_11 : Private.triples.all (test U bs 14 20 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_20_28_13 : Private.triples.all (test U bs 14 20 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_20_28_14 : Private.triples.all (test U bs 14 20 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_20_28_19 : Private.triples.all (test U bs 14 20 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_20_28_21 : Private.triples.all (test U bs 14 20 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_20_28_22 : Private.triples.all (test U bs 14 20 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_20_28_25 : Private.triples.all (test U bs 14 20 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_20_28_26 : Private.triples.all (test U bs 14 20 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_20_28_28 : Private.triples.all (test U bs 14 20 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_20_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 20 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 20 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_20_28_7,x14_20_28_11,x14_20_28_13,x14_20_28_14,x14_20_28_19,x14_20_28_21,x14_20_28_22,x14_20_28_25,x14_20_28_26,x14_20_28_28,Bool.true_and]
theorem z14_20 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 20 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 20 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_20_7,y14_20_11,y14_20_13,y14_20_14,y14_20_19,y14_20_21,y14_20_22,y14_20_25,y14_20_26,y14_20_28,Bool.true_and]
theorem x14_24_7_7 : Private.triples.all (test U bs 14 24 7 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_7_11 : Private.triples.all (test U bs 14 24 7 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_7_13 : Private.triples.all (test U bs 14 24 7 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_7_14 : Private.triples.all (test U bs 14 24 7 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_7_19 : Private.triples.all (test U bs 14 24 7 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_7_21 : Private.triples.all (test U bs 14 24 7 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_7_22 : Private.triples.all (test U bs 14 24 7 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_7_25 : Private.triples.all (test U bs 14 24 7 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_7_26 : Private.triples.all (test U bs 14 24 7 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_7_28 : Private.triples.all (test U bs 14 24 7 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_7 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 7 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_7_7,x14_24_7_11,x14_24_7_13,x14_24_7_14,x14_24_7_19,x14_24_7_21,x14_24_7_22,x14_24_7_25,x14_24_7_26,x14_24_7_28,Bool.true_and]
theorem x14_24_11_7 : Private.triples.all (test U bs 14 24 11 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_11_11 : Private.triples.all (test U bs 14 24 11 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_11_13 : Private.triples.all (test U bs 14 24 11 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_11_14 : Private.triples.all (test U bs 14 24 11 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_11_19 : Private.triples.all (test U bs 14 24 11 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_11_21 : Private.triples.all (test U bs 14 24 11 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_11_22 : Private.triples.all (test U bs 14 24 11 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_11_25 : Private.triples.all (test U bs 14 24 11 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_11_26 : Private.triples.all (test U bs 14 24 11 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_11_28 : Private.triples.all (test U bs 14 24 11 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_11 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 11 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_11_7,x14_24_11_11,x14_24_11_13,x14_24_11_14,x14_24_11_19,x14_24_11_21,x14_24_11_22,x14_24_11_25,x14_24_11_26,x14_24_11_28,Bool.true_and]
theorem x14_24_13_7 : Private.triples.all (test U bs 14 24 13 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_13_11 : Private.triples.all (test U bs 14 24 13 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_13_13 : Private.triples.all (test U bs 14 24 13 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_13_14 : Private.triples.all (test U bs 14 24 13 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_13_19 : Private.triples.all (test U bs 14 24 13 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_13_21 : Private.triples.all (test U bs 14 24 13 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_13_22 : Private.triples.all (test U bs 14 24 13 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_13_25 : Private.triples.all (test U bs 14 24 13 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_13_26 : Private.triples.all (test U bs 14 24 13 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_13_28 : Private.triples.all (test U bs 14 24 13 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_13 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 13 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_13_7,x14_24_13_11,x14_24_13_13,x14_24_13_14,x14_24_13_19,x14_24_13_21,x14_24_13_22,x14_24_13_25,x14_24_13_26,x14_24_13_28,Bool.true_and]
theorem x14_24_14_7 : Private.triples.all (test U bs 14 24 14 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_14_11 : Private.triples.all (test U bs 14 24 14 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_14_13 : Private.triples.all (test U bs 14 24 14 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_14_14 : Private.triples.all (test U bs 14 24 14 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_14_19 : Private.triples.all (test U bs 14 24 14 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_14_21 : Private.triples.all (test U bs 14 24 14 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_14_22 : Private.triples.all (test U bs 14 24 14 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_14_25 : Private.triples.all (test U bs 14 24 14 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_14_26 : Private.triples.all (test U bs 14 24 14 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_14_28 : Private.triples.all (test U bs 14 24 14 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_14 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 14 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_14_7,x14_24_14_11,x14_24_14_13,x14_24_14_14,x14_24_14_19,x14_24_14_21,x14_24_14_22,x14_24_14_25,x14_24_14_26,x14_24_14_28,Bool.true_and]
theorem x14_24_19_7 : Private.triples.all (test U bs 14 24 19 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_19_11 : Private.triples.all (test U bs 14 24 19 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_19_13 : Private.triples.all (test U bs 14 24 19 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_19_14 : Private.triples.all (test U bs 14 24 19 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_19_19 : Private.triples.all (test U bs 14 24 19 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_19_21 : Private.triples.all (test U bs 14 24 19 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_19_22 : Private.triples.all (test U bs 14 24 19 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_19_25 : Private.triples.all (test U bs 14 24 19 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_19_26 : Private.triples.all (test U bs 14 24 19 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_19_28 : Private.triples.all (test U bs 14 24 19 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_19 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 19 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_19_7,x14_24_19_11,x14_24_19_13,x14_24_19_14,x14_24_19_19,x14_24_19_21,x14_24_19_22,x14_24_19_25,x14_24_19_26,x14_24_19_28,Bool.true_and]
theorem x14_24_21_7 : Private.triples.all (test U bs 14 24 21 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_21_11 : Private.triples.all (test U bs 14 24 21 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_21_13 : Private.triples.all (test U bs 14 24 21 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_21_14 : Private.triples.all (test U bs 14 24 21 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_21_19 : Private.triples.all (test U bs 14 24 21 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_21_21 : Private.triples.all (test U bs 14 24 21 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_21_22 : Private.triples.all (test U bs 14 24 21 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_21_25 : Private.triples.all (test U bs 14 24 21 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_21_26 : Private.triples.all (test U bs 14 24 21 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_21_28 : Private.triples.all (test U bs 14 24 21 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_21 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 21 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_21_7,x14_24_21_11,x14_24_21_13,x14_24_21_14,x14_24_21_19,x14_24_21_21,x14_24_21_22,x14_24_21_25,x14_24_21_26,x14_24_21_28,Bool.true_and]
theorem x14_24_22_7 : Private.triples.all (test U bs 14 24 22 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_22_11 : Private.triples.all (test U bs 14 24 22 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_22_13 : Private.triples.all (test U bs 14 24 22 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_22_14 : Private.triples.all (test U bs 14 24 22 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_22_19 : Private.triples.all (test U bs 14 24 22 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_22_21 : Private.triples.all (test U bs 14 24 22 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_22_22 : Private.triples.all (test U bs 14 24 22 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_22_25 : Private.triples.all (test U bs 14 24 22 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_22_26 : Private.triples.all (test U bs 14 24 22 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_22_28 : Private.triples.all (test U bs 14 24 22 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_22 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 22 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_22_7,x14_24_22_11,x14_24_22_13,x14_24_22_14,x14_24_22_19,x14_24_22_21,x14_24_22_22,x14_24_22_25,x14_24_22_26,x14_24_22_28,Bool.true_and]
theorem x14_24_25_7 : Private.triples.all (test U bs 14 24 25 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_25_11 : Private.triples.all (test U bs 14 24 25 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_25_13 : Private.triples.all (test U bs 14 24 25 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_25_14 : Private.triples.all (test U bs 14 24 25 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_25_19 : Private.triples.all (test U bs 14 24 25 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_25_21 : Private.triples.all (test U bs 14 24 25 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_25_22 : Private.triples.all (test U bs 14 24 25 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_25_25 : Private.triples.all (test U bs 14 24 25 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_25_26 : Private.triples.all (test U bs 14 24 25 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_25_28 : Private.triples.all (test U bs 14 24 25 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_25 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 25 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_25_7,x14_24_25_11,x14_24_25_13,x14_24_25_14,x14_24_25_19,x14_24_25_21,x14_24_25_22,x14_24_25_25,x14_24_25_26,x14_24_25_28,Bool.true_and]
theorem x14_24_26_7 : Private.triples.all (test U bs 14 24 26 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_26_11 : Private.triples.all (test U bs 14 24 26 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_26_13 : Private.triples.all (test U bs 14 24 26 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_26_14 : Private.triples.all (test U bs 14 24 26 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_26_19 : Private.triples.all (test U bs 14 24 26 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_26_21 : Private.triples.all (test U bs 14 24 26 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_26_22 : Private.triples.all (test U bs 14 24 26 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_26_25 : Private.triples.all (test U bs 14 24 26 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_26_26 : Private.triples.all (test U bs 14 24 26 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_26_28 : Private.triples.all (test U bs 14 24 26 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_26 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 26 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_26_7,x14_24_26_11,x14_24_26_13,x14_24_26_14,x14_24_26_19,x14_24_26_21,x14_24_26_22,x14_24_26_25,x14_24_26_26,x14_24_26_28,Bool.true_and]
theorem x14_24_28_7 : Private.triples.all (test U bs 14 24 28 7) = true := by apply NatCube.center_sound (a := 7) (by decide); decide +kernel
theorem x14_24_28_11 : Private.triples.all (test U bs 14 24 28 11) = true := by apply NatCube.center_sound (a := 11) (by decide); decide +kernel
theorem x14_24_28_13 : Private.triples.all (test U bs 14 24 28 13) = true := by apply NatCube.center_sound (a := 13) (by decide); decide +kernel
theorem x14_24_28_14 : Private.triples.all (test U bs 14 24 28 14) = true := by apply NatCube.center_sound (a := 14) (by decide); decide +kernel
theorem x14_24_28_19 : Private.triples.all (test U bs 14 24 28 19) = true := by apply NatCube.center_sound (a := 19) (by decide); decide +kernel
theorem x14_24_28_21 : Private.triples.all (test U bs 14 24 28 21) = true := by apply NatCube.center_sound (a := 21) (by decide); decide +kernel
theorem x14_24_28_22 : Private.triples.all (test U bs 14 24 28 22) = true := by apply NatCube.center_sound (a := 22) (by decide); decide +kernel
theorem x14_24_28_25 : Private.triples.all (test U bs 14 24 28 25) = true := by apply NatCube.center_sound (a := 25) (by decide); decide +kernel
theorem x14_24_28_26 : Private.triples.all (test U bs 14 24 28 26) = true := by apply NatCube.center_sound (a := 26) (by decide); decide +kernel
theorem x14_24_28_28 : Private.triples.all (test U bs 14 24 28 28) = true := by apply NatCube.center_sound (a := 28) (by decide); decide +kernel
theorem y14_24_28 : Private.triples.all (fun a => Private.triples.all (test U bs 14 24 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 14 24 28 a)) = true
  simp only [List.all_cons,List.all_nil,x14_24_28_7,x14_24_28_11,x14_24_28_13,x14_24_28_14,x14_24_28_19,x14_24_28_21,x14_24_28_22,x14_24_28_25,x14_24_28_26,x14_24_28_28,Bool.true_and]
theorem z14_24 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 24 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 24 r a)) = true
  simp only [List.all_cons,List.all_nil,y14_24_7,y14_24_11,y14_24_13,y14_24_14,y14_24_19,y14_24_21,y14_24_22,y14_24_25,y14_24_26,y14_24_28,Bool.true_and]
theorem slab14 : Private.pairs.all (fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 t r a)) = true := by
  change ([3,5,6,9,10,12,17,18,20,24] : List M).all (fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs 14 t r a)) = true
  simp only [List.all_cons,List.all_nil,z14_3,z14_5,z14_6,z14_9,z14_10,z14_12,z14_17,z14_18,z14_20,z14_24,Bool.true_and]
end PC000657.Edge.Center.Run
#print axioms PC000657.Edge.Center.Run.slab14
