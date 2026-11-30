import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject6 : ¬Conditions (pts 131839) := by
  apply impossibleCut (x := 6) (y := 0) (low := 2097109) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
