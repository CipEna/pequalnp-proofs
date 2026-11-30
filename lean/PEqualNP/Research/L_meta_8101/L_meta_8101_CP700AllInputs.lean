import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Sem08
namespace Cached8101.CP700Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,0,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value J) := ⟨rules0 J ho pref,rules1 J ho pref,rules2 J ho pref,rules3 J ho pref,rules4 J ho pref,rules5 J ho pref,rules6 J ho pref,rules7 J ho pref,rules8 J ho pref,rules9 J ho pref,rules10 J ho pref,rules11 J ho pref,rules12 J ho pref,rules13 J ho pref,rules14 J ho pref,rules15 J ho pref,rules16 J ho pref,rules17 J ho pref,rules18 J ho pref,rules19 J ho pref,rules20 J ho pref,rules21 J ho pref,rules22 J ho pref,rules23 J ho pref,rules24 J ho pref,rules25 J ho pref⟩
end Cached8101.CP700Trace
