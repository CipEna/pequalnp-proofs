import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup00
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup01
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup02
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup03
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup04
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup05
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup06
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup07
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenGroup08
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup19

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
theorem noSevenCore (m : Model) (h : QueryConditions m) : False := by
  apply propositionalConflict (valuation m)
  exact {
    g0 := group0 m h
    g1 := group1 m h
    g2 := group2 m h
    g3 := group3 m h
    g4 := group4 m h
    g5 := group5 m h
    g6 := group6 m h
    g7 := group7 m h
    g8 := group8 m h
    g9 := group9 m h
    g10 := group10 m h
    g11 := group11 m h
    g12 := group12 m h
    g13 := group13 m h
    g14 := group14 m h
    g15 := group15 m h
    g16 := group16 m h
    g17 := group17 m h
    g18 := group18 m h
    g19 := group19 m h
    g20 := group20 m h
    g21 := group21 m h
    g22 := group22 m h
    g23 := group23 m h
    g24 := group24 m h
    g25 := group25 m h
    g26 := group26 m h
    g27 := group27 m h
    g28 := group28 m h
    g29 := group29 m h
    g30 := group30 m h
    g31 := group31 m h
    g32 := group32 m h
    g33 := group33 m h
    g34 := group34 m h
    g35 := group35 m h
    g36 := group36 m h
    g37 := group37 m h
    g38 := group38 m h
    g39 := group39 m h
    g40 := group40 m h
    g41 := group41 m h
    g42 := group42 m h
    g43 := group43 m h
    g44 := group44 m h
    g45 := group45 m h
    g46 := group46 m h
    g47 := group47 m h
    g48 := group48 m h
    g49 := group49 m h
  }

#print axioms noSevenCore

end Cached8101.SevenCore
