import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9TraceBlock85
namespace Cached8101.NO9Trace
open Restricted Restricted.NineCuts
set_option maxRecDepth 8000
theorem noWindow {c} (m : NineWindow c) : False := by
  obtain ⟨I⟩ := indexWindow m
  exact d186685 (value I) (inputs I)
end Cached8101.NO9Trace
