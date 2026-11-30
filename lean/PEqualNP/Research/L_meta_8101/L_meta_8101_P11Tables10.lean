import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P1Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K8P4Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K7P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P2Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Table9X10K6P3Q1
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 900000
def rest10 (k p q : Nat) : List Caps :=
  if k=7 ∧ p=2 ∧ q=2 then [⟨8,2,2,2⟩,⟨9,1,1,3⟩,⟨9,1,2,2⟩,⟨9,2,1,2⟩,⟨10,1,1,2⟩,⟨11,1,1,1⟩] else
  if k=6 ∧ p=1 ∧ q=2 then [⟨6,2,4,2⟩,⟨6,3,4,1⟩,⟨6,4,4,0⟩,⟨7,1,3,3⟩,⟨7,3,4,0⟩,⟨8,0,3,3⟩] else
  if k=6 ∧ p=2 ∧ q=2 then [⟨5,3,3,3⟩,⟨5,4,3,2⟩,⟨5,4,4,1⟩,⟨5,4,5,0⟩,⟨5,5,4,0⟩,⟨6,4,4,0⟩] else
  []
theorem tables10 {k p q m : Nat} (lo : 6≤k) (hi : k≤8) (p0 : 1≤p) (q0 : 1≤q)
    (orient : 7≤k → 2≤q)
    (parts : p+q+m+2=k) : Table (rest10 k p q) k 9 10 p q m 4 4 14 := by
  by_cases kk6 : k=6
  · subst k
    by_cases pp1 : p=1
    · subst p
      by_cases qq1 : q=1
      · subst q; have h : m=2:=by omega
        subst m; exact T910K6P1Q1.checked
      by_cases qq2 : q=2
      · subst q; have h : m=1:=by omega
        subst m; exact T910K6P1Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=0:=by omega
        subst m; exact T910K6P1Q3.checked
      omega
    by_cases pp2 : p=2
    · subst p
      by_cases qq1 : q=1
      · subst q; have h : m=1:=by omega
        subst m; exact T910K6P2Q1.checked
      by_cases qq2 : q=2
      · subst q; have h : m=0:=by omega
        subst m; exact T910K6P2Q2.checked
      omega
    by_cases pp3 : p=3
    · subst p
      by_cases qq1 : q=1
      · subst q; have h : m=0:=by omega
        subst m; exact T910K6P3Q1.checked
      omega
    omega
  by_cases kk7 : k=7
  · subst k
    by_cases pp1 : p=1
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=2:=by omega
        subst m; exact T910K7P1Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=1:=by omega
        subst m; exact T910K7P1Q3.checked
      by_cases qq4 : q=4
      · subst q; have h : m=0:=by omega
        subst m; exact T910K7P1Q4.checked
      omega
    by_cases pp2 : p=2
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=1:=by omega
        subst m; exact T910K7P2Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=0:=by omega
        subst m; exact T910K7P2Q3.checked
      omega
    by_cases pp3 : p=3
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=0:=by omega
        subst m; exact T910K7P3Q2.checked
      omega
    omega
  by_cases kk8 : k=8
  · subst k
    by_cases pp1 : p=1
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=3:=by omega
        subst m; exact T910K8P1Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=2:=by omega
        subst m; exact T910K8P1Q3.checked
      by_cases qq4 : q=4
      · subst q; have h : m=1:=by omega
        subst m; exact T910K8P1Q4.checked
      by_cases qq5 : q=5
      · subst q; have h : m=0:=by omega
        subst m; exact T910K8P1Q5.checked
      omega
    by_cases pp2 : p=2
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=2:=by omega
        subst m; exact T910K8P2Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=1:=by omega
        subst m; exact T910K8P2Q3.checked
      by_cases qq4 : q=4
      · subst q; have h : m=0:=by omega
        subst m; exact T910K8P2Q4.checked
      omega
    by_cases pp3 : p=3
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=1:=by omega
        subst m; exact T910K8P3Q2.checked
      by_cases qq3 : q=3
      · subst q; have h : m=0:=by omega
        subst m; exact T910K8P3Q3.checked
      omega
    by_cases pp4 : p=4
    · subst p
      by_cases qq2 : q=2
      · subst q; have h : m=0:=by omega
        subst m; exact T910K8P4Q2.checked
      omega
    omega
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.tables10
