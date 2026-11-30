import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject12 : ¬Conditions (pts 196863) := by
  apply impossibleCut (x := 131072) (y := 224) (low := 2097136) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
