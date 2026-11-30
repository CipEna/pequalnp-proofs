import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject2 : ¬Conditions (pts 2559) := by
  apply impossibleDead (d := 2559) (p := 0) (by decide) (by decide)
  decide
end Cached8101.Plane21
