import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem00
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem01
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem02
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem03
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem04
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem05
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem06
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem07
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSem08
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup52
namespace Cached8101.AsymSevenEight
open Cached8101.Asym
set_option linter.unusedVariables false
theorem noModel (m : Model) (h : Rules m) : False := by
  obtain ⟨n,hn,o⟩ := sortable m h
  exact propositionalConflict (value n) ⟨rules0 n hn o, rules1 n hn o, rules2 n hn o, rules3 n hn o, rules4 n hn o, rules5 n hn o, rules6 n hn o, rules7 n hn o, rules8 n hn o, rules9 n hn o, rules10 n hn o, rules11 n hn o, rules12 n hn o, rules13 n hn o, rules14 n hn o, rules15 n hn o, rules16 n hn o, rules17 n hn o, rules18 n hn o, rules19 n hn o, rules20 n hn o, rules21 n hn o, rules22 n hn o, rules23 n hn o, rules24 n hn o, rules25 n hn o, rules26 n hn o, rules27 n hn o, rules28 n hn o, rules29 n hn o, rules30 n hn o, rules31 n hn o, rules32 n hn o, rules33 n hn o, rules34 n hn o, rules35 n hn o, rules36 n hn o, rules37 n hn o, rules38 n hn o, rules39 n hn o, rules40 n hn o, rules41 n hn o, rules42 n hn o⟩
end Cached8101.AsymSevenEight
