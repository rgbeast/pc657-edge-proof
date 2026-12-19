module
public import EdgeLayerR3
public import EdgeLayerR5
public import EdgeLayerR6
public import EdgeLayerR7
public import EdgeLayerR12
public import EdgeLayerR13
public import EdgeLayerR14
public import EdgeLayerR28
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Run
open Private (M)
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem complete : reduced bs = true := by
  change ([(3, 7),(3, 13),(3, 14),(3, 28),(5, 7),(5, 11),(5, 13),(5, 14),(5, 25),(5, 26),(5, 28),(6, 7),(6, 11),(6, 13),(6, 14),(6, 25),(6, 26),(6, 28),(12, 7),(12, 13),(12, 14),(12, 19),(12, 21),(12, 22),(12, 28),(7, 7),(7, 11),(7, 13),(7, 14),(7, 25),(7, 26),(7, 28),(13, 7),(13, 13),(13, 14),(13, 19),(13, 21),(13, 22),(13, 28),(14, 7),(14, 13),(14, 14),(14, 19),(14, 21),(14, 22),(14, 28),(28, 7),(28, 13),(28, 14),(28, 28)] : List (M × M)).all (piece bs) = true
  simp only [List.all_cons,List.all_nil,p3_7,p3_13,p3_14,p3_28,p5_7,p5_11,p5_13,p5_14,p5_25,p5_26,p5_28,p6_7,p6_11,p6_13,p6_14,p6_25,p6_26,p6_28,p12_7,p12_13,p12_14,p12_19,p12_21,p12_22,p12_28,p7_7,p7_11,p7_13,p7_14,p7_25,p7_26,p7_28,p13_7,p13_13,p13_14,p13_19,p13_21,p13_22,p13_28,p14_7,p14_13,p14_14,p14_19,p14_21,p14_22,p14_28,p28_7,p28_13,p28_14,p28_28,Bool.true_and]
theorem verified : check bs = true := reduced_sound complete
end PC000657.Edge.Wing.Layers.Run
#print axioms PC000657.Edge.Wing.Layers.Run.verified
