import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem09
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem10
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Sem11
namespace Cached8101.AX2Trace
open AsymSix
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (I : Index K f c 2) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value I) := ⟨rules0 I ho pref,rules1 I ho pref,rules2 I ho pref,rules3 I ho pref,rules4 I ho pref,rules5 I ho pref,rules6 I ho pref,rules7 I ho pref,rules8 I ho pref,rules9 I ho pref,rules10 I ho pref,rules11 I ho pref,rules12 I ho pref,rules13 I ho pref,rules14 I ho pref,rules15 I ho pref,rules16 I ho pref,rules17 I ho pref,rules18 I ho pref,rules19 I ho pref,rules20 I ho pref,rules21 I ho pref,rules22 I ho pref,rules23 I ho pref,rules24 I ho pref,rules25 I ho pref,rules26 I ho pref,rules27 I ho pref,rules28 I ho pref,rules29 I ho pref,rules30 I ho pref,rules31 I ho pref,rules32 I ho pref,rules33 I ho pref,rules34 I ho pref⟩
end Cached8101.AX2Trace
