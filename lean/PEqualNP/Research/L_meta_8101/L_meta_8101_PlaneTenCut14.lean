import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject14 : ¬Conditions (pts 12927) := by
  apply impossibleCut (x := 512) (y := 0) (low := 2096351) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
