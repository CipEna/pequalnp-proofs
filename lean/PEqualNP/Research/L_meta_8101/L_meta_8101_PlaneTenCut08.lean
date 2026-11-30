import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject8 : ¬Conditions (pts 12543) := by
  apply impossibleCut (x := 128) (y := 5) (low := 2093055) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
