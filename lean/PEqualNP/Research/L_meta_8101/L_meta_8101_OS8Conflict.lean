import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8TraceBlock05
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem noWindow {c} (m : EightWindow c) : False := by
  obtain ⟨I⟩ := indexEightWindow m
  exact d17463 (value I) (inputs I)
end Cached8101.OS8Trace
