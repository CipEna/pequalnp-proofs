import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem reject5 : ¬Conditions (pts 33535) := by
  apply impossibleCut (x := 32) (y := 8) (low := 2097117) (by decide) (by decide) (by decide)
  decide
end Cached8101.Plane21
