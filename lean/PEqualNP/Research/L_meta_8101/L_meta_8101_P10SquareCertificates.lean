import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS922
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS923
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS924
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS925
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS933
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS934
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1022
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1023
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1024
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1025
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1026
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1033
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1034
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1035
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertS1044
namespace Cached8101.Cross.LinearBudget
theorem tickets9 {p q m : Nat} (low : 2≤p) (sort : p≤q) (parts : p+q+m+2=9) : Ticket 9 9 9 p q m 5 5 0 15 15 := by
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=3 := by omega
      subst m; exact S922.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=2 := by omega
      subst m; exact S923.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=1 := by omega
      subst m; exact S924.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=0 := by omega
      subst m; exact S925.checked
    omega
  by_cases eqp3 : p=3
  · subst p
    by_cases eqq3 : q=3
    · subst q; have eqm : m=1 := by omega
      subst m; exact S933.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact S934.checked
    omega
  omega

theorem tickets10 {p q m : Nat} (low : 2≤p) (sort : p≤q) (parts : p+q+m+2=10) : Ticket 10 10 10 p q m 5 5 0 15 15 := by
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=4 := by omega
      subst m; exact S1022.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=3 := by omega
      subst m; exact S1023.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=2 := by omega
      subst m; exact S1024.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=1 := by omega
      subst m; exact S1025.checked
    by_cases eqq6 : q=6
    · subst q; have eqm : m=0 := by omega
      subst m; exact S1026.checked
    omega
  by_cases eqp3 : p=3
  · subst p
    by_cases eqq3 : q=3
    · subst q; have eqm : m=2 := by omega
      subst m; exact S1033.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=1 := by omega
      subst m; exact S1034.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=0 := by omega
      subst m; exact S1035.checked
    omega
  by_cases eqp4 : p=4
  · subst p
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact S1044.checked
    omega
  omega
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.tickets9
#print axioms Cached8101.Cross.LinearBudget.tickets10

