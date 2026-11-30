import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV611
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV612
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV613
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV711
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV712
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV713
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV714
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV723
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV811
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV812
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV813
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV814
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV815
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV822
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV823
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV824
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertV833
namespace Cached8101.Cross.LinearBudget
theorem sparseTickets6 {p q m : Nat} (low : 1≤p) (sort : p≤q) (parts : p+q+m+2=6) (apart : ¬(p=2 ∧ q=2)) : Ticket 6 9 9 p q m 4 4 0 12 12 := by
  by_cases eqp1 : p=1
  · subst p
    by_cases eqq1 : q=1
    · subst q; have eqm : m=2 := by omega
      subst m; exact V611.checked
    by_cases eqq2 : q=2
    · subst q; have eqm : m=1 := by omega
      subst m; exact V612.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=0 := by omega
      subst m; exact V613.checked
    omega
  omega

theorem sparseTickets7 {p q m : Nat} (low : 1≤p) (sort : p≤q) (parts : p+q+m+2=7) (apart : ¬(p=2 ∧ q=2)) : Ticket 7 9 9 p q m 4 4 0 12 12 := by
  by_cases eqp1 : p=1
  · subst p
    by_cases eqq1 : q=1
    · subst q; have eqm : m=3 := by omega
      subst m; exact V711.checked
    by_cases eqq2 : q=2
    · subst q; have eqm : m=2 := by omega
      subst m; exact V712.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=1 := by omega
      subst m; exact V713.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact V714.checked
    omega
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq3 : q=3
    · subst q; have eqm : m=0 := by omega
      subst m; exact V723.checked
    omega
  omega

theorem sparseTickets8 {p q m : Nat} (low : 1≤p) (sort : p≤q) (parts : p+q+m+2=8) : Ticket 8 9 9 p q m 4 4 0 12 12 := by
  by_cases eqp1 : p=1
  · subst p
    by_cases eqq1 : q=1
    · subst q; have eqm : m=4 := by omega
      subst m; exact V811.checked
    by_cases eqq2 : q=2
    · subst q; have eqm : m=3 := by omega
      subst m; exact V812.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=2 := by omega
      subst m; exact V813.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=1 := by omega
      subst m; exact V814.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=0 := by omega
      subst m; exact V815.checked
    omega
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=2 := by omega
      subst m; exact V822.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=1 := by omega
      subst m; exact V823.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact V824.checked
    omega
  by_cases eqp3 : p=3
  · subst p
    by_cases eqq3 : q=3
    · subst q; have eqm : m=0 := by omega
      subst m; exact V833.checked
    omega
  omega
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.sparseTickets6
#print axioms Cached8101.Cross.LinearBudget.sparseTickets7
#print axioms Cached8101.Cross.LinearBudget.sparseTickets8

