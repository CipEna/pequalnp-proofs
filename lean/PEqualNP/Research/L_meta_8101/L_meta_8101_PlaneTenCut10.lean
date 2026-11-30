import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject10 : ¬Conditions (pts 82175) := by
  apply impossibleCut (x := 236) (y := 4096) (low := 2097146) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
