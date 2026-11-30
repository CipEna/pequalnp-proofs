import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71TraceBlock040
namespace Cached8101.FW71Trace
open FullSix
variable {single : Bool}
set_option maxRecDepth 12000
set_option linter.unusedVariables false
theorem impossible (D : Diagram 0 true) : False := d23130 (value D) (inputs D)
#print axioms impossible
end Cached8101.FW71Trace
