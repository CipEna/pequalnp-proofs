import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc00
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc01
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc02
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc03
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc04
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc05
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc06
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc07
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc08
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc09
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc10
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc11
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc12
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc13
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSrc14
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup48
namespace Cached8101.EightSquare
set_option linter.unusedVariables false
theorem conflict (m : Model) (h : Rules m) : False := by
  obtain ⟨u,pick,ord⟩ := normalize m h
  exact propositionalConflict (value u pick) ⟨group0 u pick ord, group1 u pick ord, group2 u pick ord, group3 u pick ord, group4 u pick ord, group5 u pick ord, group6 u pick ord, group7 u pick ord, group8 u pick ord, group9 u pick ord, group10 u pick ord, group11 u pick ord, group12 u pick ord, group13 u pick ord, group14 u pick ord, group15 u pick ord, group16 u pick ord, group17 u pick ord, group18 u pick ord, group19 u pick ord, group20 u pick ord, group21 u pick ord, group22 u pick ord, group23 u pick ord, group24 u pick ord, group25 u pick ord, group26 u pick ord, group27 u pick ord, group28 u pick ord, group29 u pick ord, group30 u pick ord, group31 u pick ord, group32 u pick ord, group33 u pick ord, group34 u pick ord, group35 u pick ord, group36 u pick ord, group37 u pick ord, group38 u pick ord, group39 u pick ord, group40 u pick ord, group41 u pick ord, group42 u pick ord, group43 u pick ord, group44 u pick ord, group45 u pick ord, group46 u pick ord, group47 u pick ord, group48 u pick ord, group49 u pick ord, group50 u pick ord, group51 u pick ord, group52 u pick ord, group53 u pick ord, group54 u pick ord, group55 u pick ord, group56 u pick ord⟩
#print axioms conflict
end Cached8101.EightSquare
