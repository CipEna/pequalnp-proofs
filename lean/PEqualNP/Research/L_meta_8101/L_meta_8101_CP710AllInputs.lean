import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem09
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem10
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem11
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem12
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem13
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Sem14
namespace Cached8101.CP710Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value J) := ⟨rules0 J ho pref,rules1 J ho pref,rules2 J ho pref,rules3 J ho pref,rules4 J ho pref,rules5 J ho pref,rules6 J ho pref,rules7 J ho pref,rules8 J ho pref,rules9 J ho pref,rules10 J ho pref,rules11 J ho pref,rules12 J ho pref,rules13 J ho pref,rules14 J ho pref,rules15 J ho pref,rules16 J ho pref,rules17 J ho pref,rules18 J ho pref,rules19 J ho pref,rules20 J ho pref,rules21 J ho pref,rules22 J ho pref,rules23 J ho pref,rules24 J ho pref,rules25 J ho pref,rules26 J ho pref,rules27 J ho pref,rules28 J ho pref,rules29 J ho pref,rules30 J ho pref,rules31 J ho pref,rules32 J ho pref,rules33 J ho pref,rules34 J ho pref,rules35 J ho pref,rules36 J ho pref,rules37 J ho pref,rules38 J ho pref,rules39 J ho pref,rules40 J ho pref,rules41 J ho pref,rules42 J ho pref,rules43 J ho pref,rules44 J ho pref⟩
end Cached8101.CP710Trace
