import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P2Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table10X10K9P3Q4
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 600000
theorem squareNineData {p q m : Nat} (two : 2≤p) (sorted : p≤q) (parts : p+q+m+2=9) : Table [] 9 10 10 p q m 3 3 15 := by
  by_cases pp : p=2
  · subst p
    by_cases qq2 : q=2
    · subst q; have eq : m=3:=by omega
      subst m; exact T1010K9P2Q2.checked
    by_cases qq3 : q=3
    · subst q; have eq : m=2:=by omega
      subst m; exact T1010K9P2Q3.checked
    by_cases qq4 : q=4
    · subst q; have eq : m=1:=by omega
      subst m; exact T1010K9P2Q4.checked
    by_cases qq5 : q=5
    · subst q; have eq : m=0:=by omega
      subst m; exact T1010K9P2Q5.checked
    omega
  by_cases pp : p=3
  · subst p
    by_cases qq3 : q=3
    · subst q; have eq : m=1:=by omega
      subst m; exact T1010K9P3Q3.checked
    by_cases qq4 : q=4
    · subst q; have eq : m=0:=by omega
      subst m; exact T1010K9P3Q4.checked
    omega
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.squareNineData
