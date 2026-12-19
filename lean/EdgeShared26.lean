module
public import EdgeSharedParams
public import EdgeCubeTests
@[expose] public section
namespace PC000657.Edge.Shared.Run
open Private (triples M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem x26_15_7_7 : Private.triples.all (test U bs 26 15 7 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_7_11 : Private.triples.all (test U bs 26 15 7 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_7_13 : Private.triples.all (test U bs 26 15 7 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_7_14 : Private.triples.all (test U bs 26 15 7 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_7_19 : Private.triples.all (test U bs 26 15 7 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_7_21 : Private.triples.all (test U bs 26 15 7 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_7_22 : Private.triples.all (test U bs 26 15 7 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_7_25 : Private.triples.all (test U bs 26 15 7 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_7_26 : Private.triples.all (test U bs 26 15 7 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_7_28 : Private.triples.all (test U bs 26 15 7 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_7 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 7 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_7_7,x26_15_7_11,x26_15_7_13,x26_15_7_14,x26_15_7_19,x26_15_7_21,x26_15_7_22,x26_15_7_25,x26_15_7_26,x26_15_7_28,Bool.true_and]
theorem x26_15_11_7 : Private.triples.all (test U bs 26 15 11 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_11_11 : Private.triples.all (test U bs 26 15 11 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_11_13 : Private.triples.all (test U bs 26 15 11 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_11_14 : Private.triples.all (test U bs 26 15 11 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_11_19 : Private.triples.all (test U bs 26 15 11 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_11_21 : Private.triples.all (test U bs 26 15 11 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_11_22 : Private.triples.all (test U bs 26 15 11 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_11_25 : Private.triples.all (test U bs 26 15 11 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_11_26 : Private.triples.all (test U bs 26 15 11 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_11_28 : Private.triples.all (test U bs 26 15 11 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_11 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 11 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_11_7,x26_15_11_11,x26_15_11_13,x26_15_11_14,x26_15_11_19,x26_15_11_21,x26_15_11_22,x26_15_11_25,x26_15_11_26,x26_15_11_28,Bool.true_and]
theorem x26_15_13_7 : Private.triples.all (test U bs 26 15 13 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_13_11 : Private.triples.all (test U bs 26 15 13 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_13_13 : Private.triples.all (test U bs 26 15 13 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_13_14 : Private.triples.all (test U bs 26 15 13 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_13_19 : Private.triples.all (test U bs 26 15 13 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_13_21 : Private.triples.all (test U bs 26 15 13 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_13_22 : Private.triples.all (test U bs 26 15 13 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_13_25 : Private.triples.all (test U bs 26 15 13 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_13_26 : Private.triples.all (test U bs 26 15 13 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_13_28 : Private.triples.all (test U bs 26 15 13 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_13 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 13 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_13_7,x26_15_13_11,x26_15_13_13,x26_15_13_14,x26_15_13_19,x26_15_13_21,x26_15_13_22,x26_15_13_25,x26_15_13_26,x26_15_13_28,Bool.true_and]
theorem x26_15_14_7 : Private.triples.all (test U bs 26 15 14 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_14_11 : Private.triples.all (test U bs 26 15 14 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_14_13 : Private.triples.all (test U bs 26 15 14 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_14_14 : Private.triples.all (test U bs 26 15 14 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_14_19 : Private.triples.all (test U bs 26 15 14 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_14_21 : Private.triples.all (test U bs 26 15 14 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_14_22 : Private.triples.all (test U bs 26 15 14 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_14_25 : Private.triples.all (test U bs 26 15 14 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_14_26 : Private.triples.all (test U bs 26 15 14 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_14_28 : Private.triples.all (test U bs 26 15 14 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_14 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 14 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_14_7,x26_15_14_11,x26_15_14_13,x26_15_14_14,x26_15_14_19,x26_15_14_21,x26_15_14_22,x26_15_14_25,x26_15_14_26,x26_15_14_28,Bool.true_and]
theorem x26_15_19_7 : Private.triples.all (test U bs 26 15 19 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_19_11 : Private.triples.all (test U bs 26 15 19 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_19_13 : Private.triples.all (test U bs 26 15 19 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_19_14 : Private.triples.all (test U bs 26 15 19 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_19_19 : Private.triples.all (test U bs 26 15 19 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_19_21 : Private.triples.all (test U bs 26 15 19 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_19_22 : Private.triples.all (test U bs 26 15 19 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_19_25 : Private.triples.all (test U bs 26 15 19 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_19_26 : Private.triples.all (test U bs 26 15 19 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_19_28 : Private.triples.all (test U bs 26 15 19 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_19 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 19 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_19_7,x26_15_19_11,x26_15_19_13,x26_15_19_14,x26_15_19_19,x26_15_19_21,x26_15_19_22,x26_15_19_25,x26_15_19_26,x26_15_19_28,Bool.true_and]
theorem x26_15_21_7 : Private.triples.all (test U bs 26 15 21 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_21_11 : Private.triples.all (test U bs 26 15 21 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_21_13 : Private.triples.all (test U bs 26 15 21 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_21_14 : Private.triples.all (test U bs 26 15 21 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_21_19 : Private.triples.all (test U bs 26 15 21 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_21_21 : Private.triples.all (test U bs 26 15 21 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_21_22 : Private.triples.all (test U bs 26 15 21 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_21_25 : Private.triples.all (test U bs 26 15 21 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_21_26 : Private.triples.all (test U bs 26 15 21 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_21_28 : Private.triples.all (test U bs 26 15 21 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_21 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 21 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_21_7,x26_15_21_11,x26_15_21_13,x26_15_21_14,x26_15_21_19,x26_15_21_21,x26_15_21_22,x26_15_21_25,x26_15_21_26,x26_15_21_28,Bool.true_and]
theorem x26_15_22_7 : Private.triples.all (test U bs 26 15 22 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_22_11 : Private.triples.all (test U bs 26 15 22 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_22_13 : Private.triples.all (test U bs 26 15 22 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_22_14 : Private.triples.all (test U bs 26 15 22 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_22_19 : Private.triples.all (test U bs 26 15 22 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_22_21 : Private.triples.all (test U bs 26 15 22 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_22_22 : Private.triples.all (test U bs 26 15 22 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_22_25 : Private.triples.all (test U bs 26 15 22 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_22_26 : Private.triples.all (test U bs 26 15 22 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_22_28 : Private.triples.all (test U bs 26 15 22 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_22 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 22 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_22_7,x26_15_22_11,x26_15_22_13,x26_15_22_14,x26_15_22_19,x26_15_22_21,x26_15_22_22,x26_15_22_25,x26_15_22_26,x26_15_22_28,Bool.true_and]
theorem x26_15_25_7 : Private.triples.all (test U bs 26 15 25 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_25_11 : Private.triples.all (test U bs 26 15 25 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_25_13 : Private.triples.all (test U bs 26 15 25 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_25_14 : Private.triples.all (test U bs 26 15 25 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_25_19 : Private.triples.all (test U bs 26 15 25 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_25_21 : Private.triples.all (test U bs 26 15 25 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_25_22 : Private.triples.all (test U bs 26 15 25 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_25_25 : Private.triples.all (test U bs 26 15 25 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_25_26 : Private.triples.all (test U bs 26 15 25 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_25_28 : Private.triples.all (test U bs 26 15 25 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_25 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 25 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_25_7,x26_15_25_11,x26_15_25_13,x26_15_25_14,x26_15_25_19,x26_15_25_21,x26_15_25_22,x26_15_25_25,x26_15_25_26,x26_15_25_28,Bool.true_and]
theorem x26_15_26_7 : Private.triples.all (test U bs 26 15 26 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_26_11 : Private.triples.all (test U bs 26 15 26 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_26_13 : Private.triples.all (test U bs 26 15 26 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_26_14 : Private.triples.all (test U bs 26 15 26 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_26_19 : Private.triples.all (test U bs 26 15 26 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_26_21 : Private.triples.all (test U bs 26 15 26 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_26_22 : Private.triples.all (test U bs 26 15 26 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_26_25 : Private.triples.all (test U bs 26 15 26 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_26_26 : Private.triples.all (test U bs 26 15 26 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_26_28 : Private.triples.all (test U bs 26 15 26 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_26 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 26 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_26_7,x26_15_26_11,x26_15_26_13,x26_15_26_14,x26_15_26_19,x26_15_26_21,x26_15_26_22,x26_15_26_25,x26_15_26_26,x26_15_26_28,Bool.true_and]
theorem x26_15_28_7 : Private.triples.all (test U bs 26 15 28 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_15_28_11 : Private.triples.all (test U bs 26 15 28 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_15_28_13 : Private.triples.all (test U bs 26 15 28 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_15_28_14 : Private.triples.all (test U bs 26 15 28 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_15_28_19 : Private.triples.all (test U bs 26 15 28 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_15_28_21 : Private.triples.all (test U bs 26 15 28 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_15_28_22 : Private.triples.all (test U bs 26 15 28 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_15_28_25 : Private.triples.all (test U bs 26 15 28 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_15_28_26 : Private.triples.all (test U bs 26 15 28 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_15_28_28 : Private.triples.all (test U bs 26 15 28 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_15_28 : Private.triples.all (fun a => Private.triples.all (test U bs 26 15 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 15 28 a)) = true
  simp only [List.all_cons,List.all_nil,x26_15_28_7,x26_15_28_11,x26_15_28_13,x26_15_28_14,x26_15_28_19,x26_15_28_21,x26_15_28_22,x26_15_28_25,x26_15_28_26,x26_15_28_28,Bool.true_and]
theorem z26_15 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 15 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 15 r a)) = true
  simp only [List.all_cons,List.all_nil,y26_15_7,y26_15_11,y26_15_13,y26_15_14,y26_15_19,y26_15_21,y26_15_22,y26_15_25,y26_15_26,y26_15_28,Bool.true_and]
theorem x26_23_7_7 : Private.triples.all (test U bs 26 23 7 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_7_11 : Private.triples.all (test U bs 26 23 7 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_7_13 : Private.triples.all (test U bs 26 23 7 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_7_14 : Private.triples.all (test U bs 26 23 7 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_7_19 : Private.triples.all (test U bs 26 23 7 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_7_21 : Private.triples.all (test U bs 26 23 7 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_7_22 : Private.triples.all (test U bs 26 23 7 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_7_25 : Private.triples.all (test U bs 26 23 7 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_7_26 : Private.triples.all (test U bs 26 23 7 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_7_28 : Private.triples.all (test U bs 26 23 7 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_7 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 7 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_7_7,x26_23_7_11,x26_23_7_13,x26_23_7_14,x26_23_7_19,x26_23_7_21,x26_23_7_22,x26_23_7_25,x26_23_7_26,x26_23_7_28,Bool.true_and]
theorem x26_23_11_7 : Private.triples.all (test U bs 26 23 11 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_11_11 : Private.triples.all (test U bs 26 23 11 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_11_13 : Private.triples.all (test U bs 26 23 11 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_11_14 : Private.triples.all (test U bs 26 23 11 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_11_19 : Private.triples.all (test U bs 26 23 11 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_11_21 : Private.triples.all (test U bs 26 23 11 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_11_22 : Private.triples.all (test U bs 26 23 11 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_11_25 : Private.triples.all (test U bs 26 23 11 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_11_26 : Private.triples.all (test U bs 26 23 11 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_11_28 : Private.triples.all (test U bs 26 23 11 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_11 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 11 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_11_7,x26_23_11_11,x26_23_11_13,x26_23_11_14,x26_23_11_19,x26_23_11_21,x26_23_11_22,x26_23_11_25,x26_23_11_26,x26_23_11_28,Bool.true_and]
theorem x26_23_13_7 : Private.triples.all (test U bs 26 23 13 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_13_11 : Private.triples.all (test U bs 26 23 13 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_13_13 : Private.triples.all (test U bs 26 23 13 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_13_14 : Private.triples.all (test U bs 26 23 13 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_13_19 : Private.triples.all (test U bs 26 23 13 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_13_21 : Private.triples.all (test U bs 26 23 13 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_13_22 : Private.triples.all (test U bs 26 23 13 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_13_25 : Private.triples.all (test U bs 26 23 13 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_13_26 : Private.triples.all (test U bs 26 23 13 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_13_28 : Private.triples.all (test U bs 26 23 13 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_13 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 13 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_13_7,x26_23_13_11,x26_23_13_13,x26_23_13_14,x26_23_13_19,x26_23_13_21,x26_23_13_22,x26_23_13_25,x26_23_13_26,x26_23_13_28,Bool.true_and]
theorem x26_23_14_7 : Private.triples.all (test U bs 26 23 14 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_14_11 : Private.triples.all (test U bs 26 23 14 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_14_13 : Private.triples.all (test U bs 26 23 14 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_14_14 : Private.triples.all (test U bs 26 23 14 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_14_19 : Private.triples.all (test U bs 26 23 14 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_14_21 : Private.triples.all (test U bs 26 23 14 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_14_22 : Private.triples.all (test U bs 26 23 14 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_14_25 : Private.triples.all (test U bs 26 23 14 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_14_26 : Private.triples.all (test U bs 26 23 14 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_14_28 : Private.triples.all (test U bs 26 23 14 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_14 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 14 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_14_7,x26_23_14_11,x26_23_14_13,x26_23_14_14,x26_23_14_19,x26_23_14_21,x26_23_14_22,x26_23_14_25,x26_23_14_26,x26_23_14_28,Bool.true_and]
theorem x26_23_19_7 : Private.triples.all (test U bs 26 23 19 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_19_11 : Private.triples.all (test U bs 26 23 19 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_19_13 : Private.triples.all (test U bs 26 23 19 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_19_14 : Private.triples.all (test U bs 26 23 19 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_19_19 : Private.triples.all (test U bs 26 23 19 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_19_21 : Private.triples.all (test U bs 26 23 19 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_19_22 : Private.triples.all (test U bs 26 23 19 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_19_25 : Private.triples.all (test U bs 26 23 19 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_19_26 : Private.triples.all (test U bs 26 23 19 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_19_28 : Private.triples.all (test U bs 26 23 19 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_19 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 19 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_19_7,x26_23_19_11,x26_23_19_13,x26_23_19_14,x26_23_19_19,x26_23_19_21,x26_23_19_22,x26_23_19_25,x26_23_19_26,x26_23_19_28,Bool.true_and]
theorem x26_23_21_7 : Private.triples.all (test U bs 26 23 21 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_21_11 : Private.triples.all (test U bs 26 23 21 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_21_13 : Private.triples.all (test U bs 26 23 21 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_21_14 : Private.triples.all (test U bs 26 23 21 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_21_19 : Private.triples.all (test U bs 26 23 21 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_21_21 : Private.triples.all (test U bs 26 23 21 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_21_22 : Private.triples.all (test U bs 26 23 21 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_21_25 : Private.triples.all (test U bs 26 23 21 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_21_26 : Private.triples.all (test U bs 26 23 21 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_21_28 : Private.triples.all (test U bs 26 23 21 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_21 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 21 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_21_7,x26_23_21_11,x26_23_21_13,x26_23_21_14,x26_23_21_19,x26_23_21_21,x26_23_21_22,x26_23_21_25,x26_23_21_26,x26_23_21_28,Bool.true_and]
theorem x26_23_22_7 : Private.triples.all (test U bs 26 23 22 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_22_11 : Private.triples.all (test U bs 26 23 22 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_22_13 : Private.triples.all (test U bs 26 23 22 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_22_14 : Private.triples.all (test U bs 26 23 22 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_22_19 : Private.triples.all (test U bs 26 23 22 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_22_21 : Private.triples.all (test U bs 26 23 22 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_22_22 : Private.triples.all (test U bs 26 23 22 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_22_25 : Private.triples.all (test U bs 26 23 22 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_22_26 : Private.triples.all (test U bs 26 23 22 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_22_28 : Private.triples.all (test U bs 26 23 22 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_22 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 22 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_22_7,x26_23_22_11,x26_23_22_13,x26_23_22_14,x26_23_22_19,x26_23_22_21,x26_23_22_22,x26_23_22_25,x26_23_22_26,x26_23_22_28,Bool.true_and]
theorem x26_23_25_7 : Private.triples.all (test U bs 26 23 25 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_25_11 : Private.triples.all (test U bs 26 23 25 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_25_13 : Private.triples.all (test U bs 26 23 25 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_25_14 : Private.triples.all (test U bs 26 23 25 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_25_19 : Private.triples.all (test U bs 26 23 25 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_25_21 : Private.triples.all (test U bs 26 23 25 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_25_22 : Private.triples.all (test U bs 26 23 25 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_25_25 : Private.triples.all (test U bs 26 23 25 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_25_26 : Private.triples.all (test U bs 26 23 25 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_25_28 : Private.triples.all (test U bs 26 23 25 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_25 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 25 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_25_7,x26_23_25_11,x26_23_25_13,x26_23_25_14,x26_23_25_19,x26_23_25_21,x26_23_25_22,x26_23_25_25,x26_23_25_26,x26_23_25_28,Bool.true_and]
theorem x26_23_26_7 : Private.triples.all (test U bs 26 23 26 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_26_11 : Private.triples.all (test U bs 26 23 26 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_26_13 : Private.triples.all (test U bs 26 23 26 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_26_14 : Private.triples.all (test U bs 26 23 26 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_26_19 : Private.triples.all (test U bs 26 23 26 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_26_21 : Private.triples.all (test U bs 26 23 26 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_26_22 : Private.triples.all (test U bs 26 23 26 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_26_25 : Private.triples.all (test U bs 26 23 26 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_26_26 : Private.triples.all (test U bs 26 23 26 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_26_28 : Private.triples.all (test U bs 26 23 26 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_26 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 26 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_26_7,x26_23_26_11,x26_23_26_13,x26_23_26_14,x26_23_26_19,x26_23_26_21,x26_23_26_22,x26_23_26_25,x26_23_26_26,x26_23_26_28,Bool.true_and]
theorem x26_23_28_7 : Private.triples.all (test U bs 26 23 28 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_23_28_11 : Private.triples.all (test U bs 26 23 28 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_23_28_13 : Private.triples.all (test U bs 26 23 28 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_23_28_14 : Private.triples.all (test U bs 26 23 28 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_23_28_19 : Private.triples.all (test U bs 26 23 28 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_23_28_21 : Private.triples.all (test U bs 26 23 28 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_23_28_22 : Private.triples.all (test U bs 26 23 28 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_23_28_25 : Private.triples.all (test U bs 26 23 28 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_23_28_26 : Private.triples.all (test U bs 26 23 28 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_23_28_28 : Private.triples.all (test U bs 26 23 28 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_23_28 : Private.triples.all (fun a => Private.triples.all (test U bs 26 23 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 23 28 a)) = true
  simp only [List.all_cons,List.all_nil,x26_23_28_7,x26_23_28_11,x26_23_28_13,x26_23_28_14,x26_23_28_19,x26_23_28_21,x26_23_28_22,x26_23_28_25,x26_23_28_26,x26_23_28_28,Bool.true_and]
theorem z26_23 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 23 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 23 r a)) = true
  simp only [List.all_cons,List.all_nil,y26_23_7,y26_23_11,y26_23_13,y26_23_14,y26_23_19,y26_23_21,y26_23_22,y26_23_25,y26_23_26,y26_23_28,Bool.true_and]
theorem x26_27_7_7 : Private.triples.all (test U bs 26 27 7 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_7_11 : Private.triples.all (test U bs 26 27 7 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_7_13 : Private.triples.all (test U bs 26 27 7 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_7_14 : Private.triples.all (test U bs 26 27 7 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_7_19 : Private.triples.all (test U bs 26 27 7 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_7_21 : Private.triples.all (test U bs 26 27 7 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_7_22 : Private.triples.all (test U bs 26 27 7 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_7_25 : Private.triples.all (test U bs 26 27 7 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_7_26 : Private.triples.all (test U bs 26 27 7 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_7_28 : Private.triples.all (test U bs 26 27 7 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_7 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 7 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_7_7,x26_27_7_11,x26_27_7_13,x26_27_7_14,x26_27_7_19,x26_27_7_21,x26_27_7_22,x26_27_7_25,x26_27_7_26,x26_27_7_28,Bool.true_and]
theorem x26_27_11_7 : Private.triples.all (test U bs 26 27 11 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_11_11 : Private.triples.all (test U bs 26 27 11 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_11_13 : Private.triples.all (test U bs 26 27 11 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_11_14 : Private.triples.all (test U bs 26 27 11 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_11_19 : Private.triples.all (test U bs 26 27 11 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_11_21 : Private.triples.all (test U bs 26 27 11 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_11_22 : Private.triples.all (test U bs 26 27 11 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_11_25 : Private.triples.all (test U bs 26 27 11 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_11_26 : Private.triples.all (test U bs 26 27 11 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_11_28 : Private.triples.all (test U bs 26 27 11 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_11 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 11 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_11_7,x26_27_11_11,x26_27_11_13,x26_27_11_14,x26_27_11_19,x26_27_11_21,x26_27_11_22,x26_27_11_25,x26_27_11_26,x26_27_11_28,Bool.true_and]
theorem x26_27_13_7 : Private.triples.all (test U bs 26 27 13 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_13_11 : Private.triples.all (test U bs 26 27 13 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_13_13 : Private.triples.all (test U bs 26 27 13 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_13_14 : Private.triples.all (test U bs 26 27 13 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_13_19 : Private.triples.all (test U bs 26 27 13 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_13_21 : Private.triples.all (test U bs 26 27 13 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_13_22 : Private.triples.all (test U bs 26 27 13 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_13_25 : Private.triples.all (test U bs 26 27 13 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_13_26 : Private.triples.all (test U bs 26 27 13 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_13_28 : Private.triples.all (test U bs 26 27 13 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_13 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 13 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_13_7,x26_27_13_11,x26_27_13_13,x26_27_13_14,x26_27_13_19,x26_27_13_21,x26_27_13_22,x26_27_13_25,x26_27_13_26,x26_27_13_28,Bool.true_and]
theorem x26_27_14_7 : Private.triples.all (test U bs 26 27 14 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_14_11 : Private.triples.all (test U bs 26 27 14 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_14_13 : Private.triples.all (test U bs 26 27 14 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_14_14 : Private.triples.all (test U bs 26 27 14 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_14_19 : Private.triples.all (test U bs 26 27 14 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_14_21 : Private.triples.all (test U bs 26 27 14 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_14_22 : Private.triples.all (test U bs 26 27 14 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_14_25 : Private.triples.all (test U bs 26 27 14 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_14_26 : Private.triples.all (test U bs 26 27 14 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_14_28 : Private.triples.all (test U bs 26 27 14 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_14 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 14 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_14_7,x26_27_14_11,x26_27_14_13,x26_27_14_14,x26_27_14_19,x26_27_14_21,x26_27_14_22,x26_27_14_25,x26_27_14_26,x26_27_14_28,Bool.true_and]
theorem x26_27_19_7 : Private.triples.all (test U bs 26 27 19 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_19_11 : Private.triples.all (test U bs 26 27 19 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_19_13 : Private.triples.all (test U bs 26 27 19 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_19_14 : Private.triples.all (test U bs 26 27 19 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_19_19 : Private.triples.all (test U bs 26 27 19 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_19_21 : Private.triples.all (test U bs 26 27 19 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_19_22 : Private.triples.all (test U bs 26 27 19 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_19_25 : Private.triples.all (test U bs 26 27 19 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_19_26 : Private.triples.all (test U bs 26 27 19 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_19_28 : Private.triples.all (test U bs 26 27 19 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_19 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 19 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_19_7,x26_27_19_11,x26_27_19_13,x26_27_19_14,x26_27_19_19,x26_27_19_21,x26_27_19_22,x26_27_19_25,x26_27_19_26,x26_27_19_28,Bool.true_and]
theorem x26_27_21_7 : Private.triples.all (test U bs 26 27 21 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_21_11 : Private.triples.all (test U bs 26 27 21 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_21_13 : Private.triples.all (test U bs 26 27 21 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_21_14 : Private.triples.all (test U bs 26 27 21 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_21_19 : Private.triples.all (test U bs 26 27 21 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_21_21 : Private.triples.all (test U bs 26 27 21 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_21_22 : Private.triples.all (test U bs 26 27 21 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_21_25 : Private.triples.all (test U bs 26 27 21 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_21_26 : Private.triples.all (test U bs 26 27 21 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_21_28 : Private.triples.all (test U bs 26 27 21 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_21 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 21 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_21_7,x26_27_21_11,x26_27_21_13,x26_27_21_14,x26_27_21_19,x26_27_21_21,x26_27_21_22,x26_27_21_25,x26_27_21_26,x26_27_21_28,Bool.true_and]
theorem x26_27_22_7 : Private.triples.all (test U bs 26 27 22 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_22_11 : Private.triples.all (test U bs 26 27 22 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_22_13 : Private.triples.all (test U bs 26 27 22 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_22_14 : Private.triples.all (test U bs 26 27 22 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_22_19 : Private.triples.all (test U bs 26 27 22 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_22_21 : Private.triples.all (test U bs 26 27 22 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_22_22 : Private.triples.all (test U bs 26 27 22 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_22_25 : Private.triples.all (test U bs 26 27 22 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_22_26 : Private.triples.all (test U bs 26 27 22 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_22_28 : Private.triples.all (test U bs 26 27 22 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_22 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 22 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_22_7,x26_27_22_11,x26_27_22_13,x26_27_22_14,x26_27_22_19,x26_27_22_21,x26_27_22_22,x26_27_22_25,x26_27_22_26,x26_27_22_28,Bool.true_and]
theorem x26_27_25_7 : Private.triples.all (test U bs 26 27 25 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_25_11 : Private.triples.all (test U bs 26 27 25 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_25_13 : Private.triples.all (test U bs 26 27 25 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_25_14 : Private.triples.all (test U bs 26 27 25 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_25_19 : Private.triples.all (test U bs 26 27 25 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_25_21 : Private.triples.all (test U bs 26 27 25 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_25_22 : Private.triples.all (test U bs 26 27 25 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_25_25 : Private.triples.all (test U bs 26 27 25 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_25_26 : Private.triples.all (test U bs 26 27 25 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_25_28 : Private.triples.all (test U bs 26 27 25 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_25 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 25 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_25_7,x26_27_25_11,x26_27_25_13,x26_27_25_14,x26_27_25_19,x26_27_25_21,x26_27_25_22,x26_27_25_25,x26_27_25_26,x26_27_25_28,Bool.true_and]
theorem x26_27_26_7 : Private.triples.all (test U bs 26 27 26 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_26_11 : Private.triples.all (test U bs 26 27 26 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_26_13 : Private.triples.all (test U bs 26 27 26 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_26_14 : Private.triples.all (test U bs 26 27 26 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_26_19 : Private.triples.all (test U bs 26 27 26 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_26_21 : Private.triples.all (test U bs 26 27 26 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_26_22 : Private.triples.all (test U bs 26 27 26 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_26_25 : Private.triples.all (test U bs 26 27 26 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_26_26 : Private.triples.all (test U bs 26 27 26 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_26_28 : Private.triples.all (test U bs 26 27 26 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_26 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 26 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_26_7,x26_27_26_11,x26_27_26_13,x26_27_26_14,x26_27_26_19,x26_27_26_21,x26_27_26_22,x26_27_26_25,x26_27_26_26,x26_27_26_28,Bool.true_and]
theorem x26_27_28_7 : Private.triples.all (test U bs 26 27 28 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_27_28_11 : Private.triples.all (test U bs 26 27 28 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_27_28_13 : Private.triples.all (test U bs 26 27 28 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_27_28_14 : Private.triples.all (test U bs 26 27 28 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_27_28_19 : Private.triples.all (test U bs 26 27 28 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_27_28_21 : Private.triples.all (test U bs 26 27 28 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_27_28_22 : Private.triples.all (test U bs 26 27 28 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_27_28_25 : Private.triples.all (test U bs 26 27 28 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_27_28_26 : Private.triples.all (test U bs 26 27 28 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_27_28_28 : Private.triples.all (test U bs 26 27 28 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_27_28 : Private.triples.all (fun a => Private.triples.all (test U bs 26 27 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 27 28 a)) = true
  simp only [List.all_cons,List.all_nil,x26_27_28_7,x26_27_28_11,x26_27_28_13,x26_27_28_14,x26_27_28_19,x26_27_28_21,x26_27_28_22,x26_27_28_25,x26_27_28_26,x26_27_28_28,Bool.true_and]
theorem z26_27 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 27 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 27 r a)) = true
  simp only [List.all_cons,List.all_nil,y26_27_7,y26_27_11,y26_27_13,y26_27_14,y26_27_19,y26_27_21,y26_27_22,y26_27_25,y26_27_26,y26_27_28,Bool.true_and]
theorem x26_29_7_7 : Private.triples.all (test U bs 26 29 7 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_7_11 : Private.triples.all (test U bs 26 29 7 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_7_13 : Private.triples.all (test U bs 26 29 7 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_7_14 : Private.triples.all (test U bs 26 29 7 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_7_19 : Private.triples.all (test U bs 26 29 7 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_7_21 : Private.triples.all (test U bs 26 29 7 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_7_22 : Private.triples.all (test U bs 26 29 7 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_7_25 : Private.triples.all (test U bs 26 29 7 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_7_26 : Private.triples.all (test U bs 26 29 7 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_7_28 : Private.triples.all (test U bs 26 29 7 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_7 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 7 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_7_7,x26_29_7_11,x26_29_7_13,x26_29_7_14,x26_29_7_19,x26_29_7_21,x26_29_7_22,x26_29_7_25,x26_29_7_26,x26_29_7_28,Bool.true_and]
theorem x26_29_11_7 : Private.triples.all (test U bs 26 29 11 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_11_11 : Private.triples.all (test U bs 26 29 11 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_11_13 : Private.triples.all (test U bs 26 29 11 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_11_14 : Private.triples.all (test U bs 26 29 11 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_11_19 : Private.triples.all (test U bs 26 29 11 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_11_21 : Private.triples.all (test U bs 26 29 11 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_11_22 : Private.triples.all (test U bs 26 29 11 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_11_25 : Private.triples.all (test U bs 26 29 11 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_11_26 : Private.triples.all (test U bs 26 29 11 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_11_28 : Private.triples.all (test U bs 26 29 11 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_11 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 11 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_11_7,x26_29_11_11,x26_29_11_13,x26_29_11_14,x26_29_11_19,x26_29_11_21,x26_29_11_22,x26_29_11_25,x26_29_11_26,x26_29_11_28,Bool.true_and]
theorem x26_29_13_7 : Private.triples.all (test U bs 26 29 13 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_13_11 : Private.triples.all (test U bs 26 29 13 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_13_13 : Private.triples.all (test U bs 26 29 13 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_13_14 : Private.triples.all (test U bs 26 29 13 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_13_19 : Private.triples.all (test U bs 26 29 13 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_13_21 : Private.triples.all (test U bs 26 29 13 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_13_22 : Private.triples.all (test U bs 26 29 13 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_13_25 : Private.triples.all (test U bs 26 29 13 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_13_26 : Private.triples.all (test U bs 26 29 13 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_13_28 : Private.triples.all (test U bs 26 29 13 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_13 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 13 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_13_7,x26_29_13_11,x26_29_13_13,x26_29_13_14,x26_29_13_19,x26_29_13_21,x26_29_13_22,x26_29_13_25,x26_29_13_26,x26_29_13_28,Bool.true_and]
theorem x26_29_14_7 : Private.triples.all (test U bs 26 29 14 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_14_11 : Private.triples.all (test U bs 26 29 14 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_14_13 : Private.triples.all (test U bs 26 29 14 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_14_14 : Private.triples.all (test U bs 26 29 14 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_14_19 : Private.triples.all (test U bs 26 29 14 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_14_21 : Private.triples.all (test U bs 26 29 14 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_14_22 : Private.triples.all (test U bs 26 29 14 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_14_25 : Private.triples.all (test U bs 26 29 14 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_14_26 : Private.triples.all (test U bs 26 29 14 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_14_28 : Private.triples.all (test U bs 26 29 14 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_14 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 14 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_14_7,x26_29_14_11,x26_29_14_13,x26_29_14_14,x26_29_14_19,x26_29_14_21,x26_29_14_22,x26_29_14_25,x26_29_14_26,x26_29_14_28,Bool.true_and]
theorem x26_29_19_7 : Private.triples.all (test U bs 26 29 19 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_19_11 : Private.triples.all (test U bs 26 29 19 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_19_13 : Private.triples.all (test U bs 26 29 19 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_19_14 : Private.triples.all (test U bs 26 29 19 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_19_19 : Private.triples.all (test U bs 26 29 19 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_19_21 : Private.triples.all (test U bs 26 29 19 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_19_22 : Private.triples.all (test U bs 26 29 19 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_19_25 : Private.triples.all (test U bs 26 29 19 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_19_26 : Private.triples.all (test U bs 26 29 19 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_19_28 : Private.triples.all (test U bs 26 29 19 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_19 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 19 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_19_7,x26_29_19_11,x26_29_19_13,x26_29_19_14,x26_29_19_19,x26_29_19_21,x26_29_19_22,x26_29_19_25,x26_29_19_26,x26_29_19_28,Bool.true_and]
theorem x26_29_21_7 : Private.triples.all (test U bs 26 29 21 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_21_11 : Private.triples.all (test U bs 26 29 21 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_21_13 : Private.triples.all (test U bs 26 29 21 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_21_14 : Private.triples.all (test U bs 26 29 21 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_21_19 : Private.triples.all (test U bs 26 29 21 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_21_21 : Private.triples.all (test U bs 26 29 21 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_21_22 : Private.triples.all (test U bs 26 29 21 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_21_25 : Private.triples.all (test U bs 26 29 21 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_21_26 : Private.triples.all (test U bs 26 29 21 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_21_28 : Private.triples.all (test U bs 26 29 21 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_21 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 21 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_21_7,x26_29_21_11,x26_29_21_13,x26_29_21_14,x26_29_21_19,x26_29_21_21,x26_29_21_22,x26_29_21_25,x26_29_21_26,x26_29_21_28,Bool.true_and]
theorem x26_29_22_7 : Private.triples.all (test U bs 26 29 22 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_22_11 : Private.triples.all (test U bs 26 29 22 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_22_13 : Private.triples.all (test U bs 26 29 22 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_22_14 : Private.triples.all (test U bs 26 29 22 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_22_19 : Private.triples.all (test U bs 26 29 22 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_22_21 : Private.triples.all (test U bs 26 29 22 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_22_22 : Private.triples.all (test U bs 26 29 22 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_22_25 : Private.triples.all (test U bs 26 29 22 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_22_26 : Private.triples.all (test U bs 26 29 22 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_22_28 : Private.triples.all (test U bs 26 29 22 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_22 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 22 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_22_7,x26_29_22_11,x26_29_22_13,x26_29_22_14,x26_29_22_19,x26_29_22_21,x26_29_22_22,x26_29_22_25,x26_29_22_26,x26_29_22_28,Bool.true_and]
theorem x26_29_25_7 : Private.triples.all (test U bs 26 29 25 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_25_11 : Private.triples.all (test U bs 26 29 25 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_25_13 : Private.triples.all (test U bs 26 29 25 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_25_14 : Private.triples.all (test U bs 26 29 25 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_25_19 : Private.triples.all (test U bs 26 29 25 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_25_21 : Private.triples.all (test U bs 26 29 25 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_25_22 : Private.triples.all (test U bs 26 29 25 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_25_25 : Private.triples.all (test U bs 26 29 25 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_25_26 : Private.triples.all (test U bs 26 29 25 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_25_28 : Private.triples.all (test U bs 26 29 25 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_25 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 25 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_25_7,x26_29_25_11,x26_29_25_13,x26_29_25_14,x26_29_25_19,x26_29_25_21,x26_29_25_22,x26_29_25_25,x26_29_25_26,x26_29_25_28,Bool.true_and]
theorem x26_29_26_7 : Private.triples.all (test U bs 26 29 26 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_26_11 : Private.triples.all (test U bs 26 29 26 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_26_13 : Private.triples.all (test U bs 26 29 26 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_26_14 : Private.triples.all (test U bs 26 29 26 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_26_19 : Private.triples.all (test U bs 26 29 26 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_26_21 : Private.triples.all (test U bs 26 29 26 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_26_22 : Private.triples.all (test U bs 26 29 26 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_26_25 : Private.triples.all (test U bs 26 29 26 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_26_26 : Private.triples.all (test U bs 26 29 26 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_26_28 : Private.triples.all (test U bs 26 29 26 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_26 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 26 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_26_7,x26_29_26_11,x26_29_26_13,x26_29_26_14,x26_29_26_19,x26_29_26_21,x26_29_26_22,x26_29_26_25,x26_29_26_26,x26_29_26_28,Bool.true_and]
theorem x26_29_28_7 : Private.triples.all (test U bs 26 29 28 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_29_28_11 : Private.triples.all (test U bs 26 29 28 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_29_28_13 : Private.triples.all (test U bs 26 29 28 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_29_28_14 : Private.triples.all (test U bs 26 29 28 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_29_28_19 : Private.triples.all (test U bs 26 29 28 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_29_28_21 : Private.triples.all (test U bs 26 29 28 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_29_28_22 : Private.triples.all (test U bs 26 29 28 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_29_28_25 : Private.triples.all (test U bs 26 29 28 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_29_28_26 : Private.triples.all (test U bs 26 29 28 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_29_28_28 : Private.triples.all (test U bs 26 29 28 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_29_28 : Private.triples.all (fun a => Private.triples.all (test U bs 26 29 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 29 28 a)) = true
  simp only [List.all_cons,List.all_nil,x26_29_28_7,x26_29_28_11,x26_29_28_13,x26_29_28_14,x26_29_28_19,x26_29_28_21,x26_29_28_22,x26_29_28_25,x26_29_28_26,x26_29_28_28,Bool.true_and]
theorem z26_29 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 29 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 29 r a)) = true
  simp only [List.all_cons,List.all_nil,y26_29_7,y26_29_11,y26_29_13,y26_29_14,y26_29_19,y26_29_21,y26_29_22,y26_29_25,y26_29_26,y26_29_28,Bool.true_and]
theorem x26_30_7_7 : Private.triples.all (test U bs 26 30 7 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_7_11 : Private.triples.all (test U bs 26 30 7 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_7_13 : Private.triples.all (test U bs 26 30 7 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_7_14 : Private.triples.all (test U bs 26 30 7 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_7_19 : Private.triples.all (test U bs 26 30 7 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_7_21 : Private.triples.all (test U bs 26 30 7 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_7_22 : Private.triples.all (test U bs 26 30 7 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_7_25 : Private.triples.all (test U bs 26 30 7 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_7_26 : Private.triples.all (test U bs 26 30 7 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_7_28 : Private.triples.all (test U bs 26 30 7 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_7 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 7 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 7 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_7_7,x26_30_7_11,x26_30_7_13,x26_30_7_14,x26_30_7_19,x26_30_7_21,x26_30_7_22,x26_30_7_25,x26_30_7_26,x26_30_7_28,Bool.true_and]
theorem x26_30_11_7 : Private.triples.all (test U bs 26 30 11 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_11_11 : Private.triples.all (test U bs 26 30 11 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_11_13 : Private.triples.all (test U bs 26 30 11 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_11_14 : Private.triples.all (test U bs 26 30 11 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_11_19 : Private.triples.all (test U bs 26 30 11 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_11_21 : Private.triples.all (test U bs 26 30 11 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_11_22 : Private.triples.all (test U bs 26 30 11 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_11_25 : Private.triples.all (test U bs 26 30 11 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_11_26 : Private.triples.all (test U bs 26 30 11 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_11_28 : Private.triples.all (test U bs 26 30 11 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_11 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 11 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 11 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_11_7,x26_30_11_11,x26_30_11_13,x26_30_11_14,x26_30_11_19,x26_30_11_21,x26_30_11_22,x26_30_11_25,x26_30_11_26,x26_30_11_28,Bool.true_and]
theorem x26_30_13_7 : Private.triples.all (test U bs 26 30 13 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_13_11 : Private.triples.all (test U bs 26 30 13 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_13_13 : Private.triples.all (test U bs 26 30 13 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_13_14 : Private.triples.all (test U bs 26 30 13 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_13_19 : Private.triples.all (test U bs 26 30 13 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_13_21 : Private.triples.all (test U bs 26 30 13 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_13_22 : Private.triples.all (test U bs 26 30 13 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_13_25 : Private.triples.all (test U bs 26 30 13 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_13_26 : Private.triples.all (test U bs 26 30 13 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_13_28 : Private.triples.all (test U bs 26 30 13 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_13 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 13 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 13 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_13_7,x26_30_13_11,x26_30_13_13,x26_30_13_14,x26_30_13_19,x26_30_13_21,x26_30_13_22,x26_30_13_25,x26_30_13_26,x26_30_13_28,Bool.true_and]
theorem x26_30_14_7 : Private.triples.all (test U bs 26 30 14 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_14_11 : Private.triples.all (test U bs 26 30 14 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_14_13 : Private.triples.all (test U bs 26 30 14 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_14_14 : Private.triples.all (test U bs 26 30 14 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_14_19 : Private.triples.all (test U bs 26 30 14 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_14_21 : Private.triples.all (test U bs 26 30 14 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_14_22 : Private.triples.all (test U bs 26 30 14 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_14_25 : Private.triples.all (test U bs 26 30 14 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_14_26 : Private.triples.all (test U bs 26 30 14 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_14_28 : Private.triples.all (test U bs 26 30 14 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_14 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 14 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 14 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_14_7,x26_30_14_11,x26_30_14_13,x26_30_14_14,x26_30_14_19,x26_30_14_21,x26_30_14_22,x26_30_14_25,x26_30_14_26,x26_30_14_28,Bool.true_and]
theorem x26_30_19_7 : Private.triples.all (test U bs 26 30 19 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_19_11 : Private.triples.all (test U bs 26 30 19 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_19_13 : Private.triples.all (test U bs 26 30 19 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_19_14 : Private.triples.all (test U bs 26 30 19 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_19_19 : Private.triples.all (test U bs 26 30 19 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_19_21 : Private.triples.all (test U bs 26 30 19 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_19_22 : Private.triples.all (test U bs 26 30 19 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_19_25 : Private.triples.all (test U bs 26 30 19 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_19_26 : Private.triples.all (test U bs 26 30 19 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_19_28 : Private.triples.all (test U bs 26 30 19 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_19 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 19 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 19 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_19_7,x26_30_19_11,x26_30_19_13,x26_30_19_14,x26_30_19_19,x26_30_19_21,x26_30_19_22,x26_30_19_25,x26_30_19_26,x26_30_19_28,Bool.true_and]
theorem x26_30_21_7 : Private.triples.all (test U bs 26 30 21 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_21_11 : Private.triples.all (test U bs 26 30 21 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_21_13 : Private.triples.all (test U bs 26 30 21 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_21_14 : Private.triples.all (test U bs 26 30 21 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_21_19 : Private.triples.all (test U bs 26 30 21 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_21_21 : Private.triples.all (test U bs 26 30 21 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_21_22 : Private.triples.all (test U bs 26 30 21 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_21_25 : Private.triples.all (test U bs 26 30 21 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_21_26 : Private.triples.all (test U bs 26 30 21 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_21_28 : Private.triples.all (test U bs 26 30 21 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_21 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 21 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 21 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_21_7,x26_30_21_11,x26_30_21_13,x26_30_21_14,x26_30_21_19,x26_30_21_21,x26_30_21_22,x26_30_21_25,x26_30_21_26,x26_30_21_28,Bool.true_and]
theorem x26_30_22_7 : Private.triples.all (test U bs 26 30 22 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_22_11 : Private.triples.all (test U bs 26 30 22 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_22_13 : Private.triples.all (test U bs 26 30 22 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_22_14 : Private.triples.all (test U bs 26 30 22 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_22_19 : Private.triples.all (test U bs 26 30 22 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_22_21 : Private.triples.all (test U bs 26 30 22 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_22_22 : Private.triples.all (test U bs 26 30 22 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_22_25 : Private.triples.all (test U bs 26 30 22 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_22_26 : Private.triples.all (test U bs 26 30 22 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_22_28 : Private.triples.all (test U bs 26 30 22 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_22 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 22 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 22 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_22_7,x26_30_22_11,x26_30_22_13,x26_30_22_14,x26_30_22_19,x26_30_22_21,x26_30_22_22,x26_30_22_25,x26_30_22_26,x26_30_22_28,Bool.true_and]
theorem x26_30_25_7 : Private.triples.all (test U bs 26 30 25 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_25_11 : Private.triples.all (test U bs 26 30 25 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_25_13 : Private.triples.all (test U bs 26 30 25 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_25_14 : Private.triples.all (test U bs 26 30 25 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_25_19 : Private.triples.all (test U bs 26 30 25 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_25_21 : Private.triples.all (test U bs 26 30 25 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_25_22 : Private.triples.all (test U bs 26 30 25 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_25_25 : Private.triples.all (test U bs 26 30 25 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_25_26 : Private.triples.all (test U bs 26 30 25 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_25_28 : Private.triples.all (test U bs 26 30 25 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_25 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 25 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 25 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_25_7,x26_30_25_11,x26_30_25_13,x26_30_25_14,x26_30_25_19,x26_30_25_21,x26_30_25_22,x26_30_25_25,x26_30_25_26,x26_30_25_28,Bool.true_and]
theorem x26_30_26_7 : Private.triples.all (test U bs 26 30 26 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_26_11 : Private.triples.all (test U bs 26 30 26 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_26_13 : Private.triples.all (test U bs 26 30 26 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_26_14 : Private.triples.all (test U bs 26 30 26 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_26_19 : Private.triples.all (test U bs 26 30 26 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_26_21 : Private.triples.all (test U bs 26 30 26 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_26_22 : Private.triples.all (test U bs 26 30 26 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_26_25 : Private.triples.all (test U bs 26 30 26 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_26_26 : Private.triples.all (test U bs 26 30 26 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_26_28 : Private.triples.all (test U bs 26 30 26 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_26 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 26 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 26 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_26_7,x26_30_26_11,x26_30_26_13,x26_30_26_14,x26_30_26_19,x26_30_26_21,x26_30_26_22,x26_30_26_25,x26_30_26_26,x26_30_26_28,Bool.true_and]
theorem x26_30_28_7 : Private.triples.all (test U bs 26 30 28 7) = true := by apply NatCube.shared_sound (a := 7) (by decide); decide +kernel
theorem x26_30_28_11 : Private.triples.all (test U bs 26 30 28 11) = true := by apply NatCube.shared_sound (a := 11) (by decide); decide +kernel
theorem x26_30_28_13 : Private.triples.all (test U bs 26 30 28 13) = true := by apply NatCube.shared_sound (a := 13) (by decide); decide +kernel
theorem x26_30_28_14 : Private.triples.all (test U bs 26 30 28 14) = true := by apply NatCube.shared_sound (a := 14) (by decide); decide +kernel
theorem x26_30_28_19 : Private.triples.all (test U bs 26 30 28 19) = true := by apply NatCube.shared_sound (a := 19) (by decide); decide +kernel
theorem x26_30_28_21 : Private.triples.all (test U bs 26 30 28 21) = true := by apply NatCube.shared_sound (a := 21) (by decide); decide +kernel
theorem x26_30_28_22 : Private.triples.all (test U bs 26 30 28 22) = true := by apply NatCube.shared_sound (a := 22) (by decide); decide +kernel
theorem x26_30_28_25 : Private.triples.all (test U bs 26 30 28 25) = true := by apply NatCube.shared_sound (a := 25) (by decide); decide +kernel
theorem x26_30_28_26 : Private.triples.all (test U bs 26 30 28 26) = true := by apply NatCube.shared_sound (a := 26) (by decide); decide +kernel
theorem x26_30_28_28 : Private.triples.all (test U bs 26 30 28 28) = true := by apply NatCube.shared_sound (a := 28) (by decide); decide +kernel
theorem y26_30_28 : Private.triples.all (fun a => Private.triples.all (test U bs 26 30 28 a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun a => Private.triples.all (test U bs 26 30 28 a)) = true
  simp only [List.all_cons,List.all_nil,x26_30_28_7,x26_30_28_11,x26_30_28_13,x26_30_28_14,x26_30_28_19,x26_30_28_21,x26_30_28_22,x26_30_28_25,x26_30_28_26,x26_30_28_28,Bool.true_and]
theorem z26_30 : Private.triples.all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 30 r a)) = true := by
  change ([7,11,13,14,19,21,22,25,26,28] : List M).all (fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 30 r a)) = true
  simp only [List.all_cons,List.all_nil,y26_30_7,y26_30_11,y26_30_13,y26_30_14,y26_30_19,y26_30_21,y26_30_22,y26_30_25,y26_30_26,y26_30_28,Bool.true_and]
theorem slab26 : fours.all (fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 t r a)) = true := by
  change ([15,23,27,29,30] : List M).all (fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs 26 t r a)) = true
  simp only [List.all_cons,List.all_nil,z26_15,z26_23,z26_27,z26_29,z26_30,Bool.true_and]
end PC000657.Edge.Shared.Run
#print axioms PC000657.Edge.Shared.Run.slab26
