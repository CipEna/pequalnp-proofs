import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near10P1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near10P2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near10P3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near10P4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near10P5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near11P1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near11P2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near11P3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near11P4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Near11P5
namespace Cached8101.Cross.LinearBudget
theorem nearTickets10 {p q m : Nat} (low : 1≤p) (high : 2≤q) (parts : p+q+m+2=9) : Ticket 9 9 10 p q m 5 5 0 15 15 := by
  by_cases eqp1 : p=1
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=4 := by omega
      subst m; exact N10P1Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=3 := by omega
      subst m; exact N10P1Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=2 := by omega
      subst m; exact N10P1Q4.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=1 := by omega
      subst m; exact N10P1Q5.checked
    by_cases eqq6 : q=6
    · subst q; have eqm : m=0 := by omega
      subst m; exact N10P1Q6.checked
    omega
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=3 := by omega
      subst m; exact N10P2Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=2 := by omega
      subst m; exact N10P2Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=1 := by omega
      subst m; exact N10P2Q4.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=0 := by omega
      subst m; exact N10P2Q5.checked
    omega
  by_cases eqp3 : p=3
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=2 := by omega
      subst m; exact N10P3Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=1 := by omega
      subst m; exact N10P3Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact N10P3Q4.checked
    omega
  by_cases eqp4 : p=4
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=1 := by omega
      subst m; exact N10P4Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=0 := by omega
      subst m; exact N10P4Q3.checked
    omega
  by_cases eqp5 : p=5
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=0 := by omega
      subst m; exact N10P5Q2.checked
    omega
  omega
theorem nearTickets11 {p q m : Nat} (low : 1≤p) (high : 2≤q) (parts : p+q+m+2=9) : Ticket 9 9 11 p q m 5 5 0 15 15 := by
  by_cases eqp1 : p=1
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=4 := by omega
      subst m; exact N11P1Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=3 := by omega
      subst m; exact N11P1Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=2 := by omega
      subst m; exact N11P1Q4.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=1 := by omega
      subst m; exact N11P1Q5.checked
    by_cases eqq6 : q=6
    · subst q; have eqm : m=0 := by omega
      subst m; exact N11P1Q6.checked
    omega
  by_cases eqp2 : p=2
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=3 := by omega
      subst m; exact N11P2Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=2 := by omega
      subst m; exact N11P2Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=1 := by omega
      subst m; exact N11P2Q4.checked
    by_cases eqq5 : q=5
    · subst q; have eqm : m=0 := by omega
      subst m; exact N11P2Q5.checked
    omega
  by_cases eqp3 : p=3
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=2 := by omega
      subst m; exact N11P3Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=1 := by omega
      subst m; exact N11P3Q3.checked
    by_cases eqq4 : q=4
    · subst q; have eqm : m=0 := by omega
      subst m; exact N11P3Q4.checked
    omega
  by_cases eqp4 : p=4
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=1 := by omega
      subst m; exact N11P4Q2.checked
    by_cases eqq3 : q=3
    · subst q; have eqm : m=0 := by omega
      subst m; exact N11P4Q3.checked
    omega
  by_cases eqp5 : p=5
  · subst p
    by_cases eqq2 : q=2
    · subst q; have eqm : m=0 := by omega
      subst m; exact N11P5Q2.checked
    omega
  omega
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.nearTickets10
#print axioms Cached8101.Cross.LinearBudget.nearTickets11

