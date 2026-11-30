import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Join
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Pairs8
namespace Cached8101.Cross.Hall
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
attribute [local irreducible] checkPair Guard m3 mask tab0L tab0R tab1L tab1R tab2L tab2R tab3L tab3R tab4L tab4R tab5L tab5R tab6L tab6R tab7L tab7R tab8L tab8R
theorem noSquareWindow (k:Fin 9):¬Window (oriented k false):=by
  fin_cases k
  · exact windowTest (E:=oriented 0 false) (left:=tab0L) (right:=tab0R) guard0L guard0R pairs0
  · exact windowTest (E:=oriented 1 false) (left:=tab1L) (right:=tab1R) guard1L guard1R pairs1
  · exact windowTest (E:=oriented 2 false) (left:=tab2L) (right:=tab2R) guard2L guard2R pairs2
  · exact windowTest (E:=oriented 3 false) (left:=tab3L) (right:=tab3R) guard3L guard3R pairs3
  · exact windowTest (E:=oriented 4 false) (left:=tab4L) (right:=tab4R) guard4L guard4R pairs4
  · exact windowTest (E:=oriented 5 false) (left:=tab5L) (right:=tab5R) guard5L guard5R pairs5
  · exact windowTest (E:=oriented 6 false) (left:=tab6L) (right:=tab6R) guard6L guard6R pairs6
  · exact windowTest (E:=oriented 7 false) (left:=tab7L) (right:=tab7R) guard7L guard7R pairs7
  · exact windowTest (E:=oriented 8 false) (left:=tab8L) (right:=tab8R) guard8L guard8R pairs8
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.noSquareWindow

