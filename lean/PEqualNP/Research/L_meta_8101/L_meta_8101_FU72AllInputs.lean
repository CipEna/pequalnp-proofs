import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Sem04
namespace Cached8101.FU72Trace
open FullSix
variable {single : Bool}
set_option maxRecDepth 12000
set_option linter.unusedVariables false
theorem inputs (D : Diagram 2 single) : Inputs (value D) := ⟨rules0 D,rules1 D,rules2 D,rules3 D,rules4 D,rules5 D,rules6 D,rules7 D,rules8 D,rules9 D⟩
end Cached8101.FU72Trace
