import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject17 : ¬Conditions (pts 721023) := by
  apply impossibleCut (x := 0) (y := 0) (low := 2097104) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
