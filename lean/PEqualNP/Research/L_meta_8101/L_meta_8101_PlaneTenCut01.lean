import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject1 : ¬Conditions (pts 1535) := by
  apply impossibleDead (d := 1535) (p := 8) (by decide) (by decide)
  decide
end Cached8101.Plane21
