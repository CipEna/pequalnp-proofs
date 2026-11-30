import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Sem09
namespace Cached8101.AX1Trace
open AsymSix
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (I : Index K f c 1) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value I) := ⟨rules0 I ho pref,rules1 I ho pref,rules2 I ho pref,rules3 I ho pref,rules4 I ho pref,rules5 I ho pref,rules6 I ho pref,rules7 I ho pref,rules8 I ho pref,rules9 I ho pref,rules10 I ho pref,rules11 I ho pref,rules12 I ho pref,rules13 I ho pref,rules14 I ho pref,rules15 I ho pref,rules16 I ho pref,rules17 I ho pref,rules18 I ho pref,rules19 I ho pref,rules20 I ho pref,rules21 I ho pref,rules22 I ho pref,rules23 I ho pref,rules24 I ho pref,rules25 I ho pref,rules26 I ho pref,rules27 I ho pref,rules28 I ho pref⟩
end Cached8101.AX1Trace
