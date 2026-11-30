import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem09
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem10
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem11
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem12
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem13
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem14
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem15
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem16
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem17
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem18
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem19
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem20
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800Sem21
namespace Cached8101.PB800Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem inputs {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (count : (paired f).card=8) (all : ∀ d, SixCore.core K.A K.B d = tagged f d) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Inputs (value J) := ⟨rules0 J count all ho pref,rules1 J count all ho pref,rules2 J count all ho pref,rules3 J count all ho pref,rules4 J count all ho pref,rules5 J count all ho pref,rules6 J count all ho pref,rules7 J count all ho pref,rules8 J count all ho pref,rules9 J count all ho pref,rules10 J count all ho pref,rules11 J count all ho pref,rules12 J count all ho pref,rules13 J count all ho pref,rules14 J count all ho pref,rules15 J count all ho pref,rules16 J count all ho pref,rules17 J count all ho pref,rules18 J count all ho pref,rules19 J count all ho pref,rules20 J count all ho pref,rules21 J count all ho pref,rules22 J count all ho pref,rules23 J count all ho pref,rules24 J count all ho pref,rules25 J count all ho pref,rules26 J count all ho pref,rules27 J count all ho pref,rules28 J count all ho pref,rules29 J count all ho pref,rules30 J count all ho pref,rules31 J count all ho pref,rules32 J count all ho pref,rules33 J count all ho pref,rules34 J count all ho pref,rules35 J count all ho pref,rules36 J count all ho pref,rules37 J count all ho pref,rules38 J count all ho pref,rules39 J count all ho pref,rules40 J count all ho pref,rules41 J count all ho pref,rules42 J count all ho pref,rules43 J count all ho pref,rules44 J count all ho pref,rules45 J count all ho pref,rules46 J count all ho pref,rules47 J count all ho pref,rules48 J count all ho pref,rules49 J count all ho pref,rules50 J count all ho pref,rules51 J count all ho pref,rules52 J count all ho pref,rules53 J count all ho pref,rules54 J count all ho pref,rules55 J count all ho pref,rules56 J count all ho pref,rules57 J count all ho pref,rules58 J count all ho pref,rules59 J count all ho pref,rules60 J count all ho pref,rules61 J count all ho pref,rules62 J count all ho pref,rules63 J count all ho pref,rules64 J count all ho pref⟩
end Cached8101.PB800Trace
