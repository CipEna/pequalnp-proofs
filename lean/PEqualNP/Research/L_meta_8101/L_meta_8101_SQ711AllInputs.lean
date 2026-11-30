import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem09
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem10
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem11
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem12
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem13
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem14
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem15
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem16
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem17
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem18
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem19
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem20
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem21
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem22
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem23
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Sem24
namespace Cached8101.SQ711Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,1⟩ : Shape)) (count : (paired f).card=7) (coresz : ∀ d, (SixCore.core K.A K.B d).card=8) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value J) := ⟨rules0 J count coresz ho pref,rules1 J count coresz ho pref,rules2 J count coresz ho pref,rules3 J count coresz ho pref,rules4 J count coresz ho pref,rules5 J count coresz ho pref,rules6 J count coresz ho pref,rules7 J count coresz ho pref,rules8 J count coresz ho pref,rules9 J count coresz ho pref,rules10 J count coresz ho pref,rules11 J count coresz ho pref,rules12 J count coresz ho pref,rules13 J count coresz ho pref,rules14 J count coresz ho pref,rules15 J count coresz ho pref,rules16 J count coresz ho pref,rules17 J count coresz ho pref,rules18 J count coresz ho pref,rules19 J count coresz ho pref,rules20 J count coresz ho pref,rules21 J count coresz ho pref,rules22 J count coresz ho pref,rules23 J count coresz ho pref,rules24 J count coresz ho pref,rules25 J count coresz ho pref,rules26 J count coresz ho pref,rules27 J count coresz ho pref,rules28 J count coresz ho pref,rules29 J count coresz ho pref,rules30 J count coresz ho pref,rules31 J count coresz ho pref,rules32 J count coresz ho pref,rules33 J count coresz ho pref,rules34 J count coresz ho pref,rules35 J count coresz ho pref,rules36 J count coresz ho pref,rules37 J count coresz ho pref,rules38 J count coresz ho pref,rules39 J count coresz ho pref,rules40 J count coresz ho pref,rules41 J count coresz ho pref,rules42 J count coresz ho pref,rules43 J count coresz ho pref,rules44 J count coresz ho pref,rules45 J count coresz ho pref,rules46 J count coresz ho pref,rules47 J count coresz ho pref,rules48 J count coresz ho pref,rules49 J count coresz ho pref,rules50 J count coresz ho pref,rules51 J count coresz ho pref,rules52 J count coresz ho pref,rules53 J count coresz ho pref,rules54 J count coresz ho pref,rules55 J count coresz ho pref,rules56 J count coresz ho pref,rules57 J count coresz ho pref,rules58 J count coresz ho pref,rules59 J count coresz ho pref,rules60 J count coresz ho pref,rules61 J count coresz ho pref,rules62 J count coresz ho pref,rules63 J count coresz ho pref,rules64 J count coresz ho pref,rules65 J count coresz ho pref,rules66 J count coresz ho pref,rules67 J count coresz ho pref,rules68 J count coresz ho pref,rules69 J count coresz ho pref,rules70 J count coresz ho pref,rules71 J count coresz ho pref,rules72 J count coresz ho pref,rules73 J count coresz ho pref⟩
end Cached8101.SQ711Trace
