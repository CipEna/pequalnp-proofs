import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g768 : G := {(1,4),(2,3),(3,2),(4,1),(5,4),(5,7),(6,6),(6,8),(7,5),(7,7),(8,0)}
theorem n768 {P : G→Prop} (D : Theory P) : ¬P g768 :=
  lastNode D _ [0,1,2,5,6] [1,2,5] true false (by decide) (by decide) (by decide)
def g769 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(5,6),(6,1),(6,4),(7,7),(7,8),(8,0)}
theorem n769 {P : G→Prop} (D : Theory P) : ¬P g769 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g770 : G := {(1,6),(2,4),(3,5),(4,2),(5,3),(5,4),(6,1),(6,3),(7,7),(7,8),(8,0)}
theorem n770 {P : G→Prop} (D : Theory P) : ¬P g770 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g771 : G := {(1,3),(2,4),(3,1),(4,2),(5,3),(5,6),(6,4),(6,5),(7,7),(7,8),(8,0)}
theorem n771 {P : G→Prop} (D : Theory P) : ¬P g771 :=
  lastNode D _ [0,1,2,5,7] [1,2,5] true false (by decide) (by decide) (by decide)
def g772 : G := {(1,7),(2,5),(3,4),(4,3),(5,2),(5,4),(6,6),(6,8),(7,1),(7,7),(8,0)}
theorem n772 {P : G→Prop} (D : Theory P) : ¬P g772 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g773 : G := {(1,5),(2,3),(3,2),(4,7),(5,1),(5,4),(6,6),(6,8),(7,4),(7,7),(8,0)}
theorem n773 {P : G→Prop} (D : Theory P) : ¬P g773 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g774 : G := {(1,6),(2,7),(3,4),(4,3),(5,5),(5,8),(6,1),(6,6),(7,2),(7,7),(8,0)}
theorem n774 {P : G→Prop} (D : Theory P) : ¬P g774 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g775 : G := {(0,8),(1,0),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,6),(7,7),(8,1)}
theorem n775 {P : G→Prop} (D : Theory P) : ¬P g775 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g776 : G := {(0,8),(1,0),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,5),(7,7),(8,1)}
theorem n776 {P : G→Prop} (D : Theory P) : ¬P g776 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g777 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(6,8),(7,0),(7,7),(8,5)}
theorem n777 {P : G→Prop} (D : Theory P) : ¬P g777 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g778 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,1)}
theorem n778 {P : G→Prop} (D : Theory P) : ¬P g778 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g779 : G := {(0,8),(1,0),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,1)}
theorem n779 {P : G→Prop} (D : Theory P) : ¬P g779 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g780 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,5),(7,1),(7,7),(8,6)}
theorem n780 {P : G→Prop} (D : Theory P) : ¬P g780 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g781 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,7),(6,0),(6,5),(7,5),(7,7),(8,6)}
theorem n781 {P : G→Prop} (D : Theory P) : ¬P g781 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g782 : G := {(0,8),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,7),(8,1),(8,6)}
theorem n782 {P : G→Prop} (D : Theory P) : ¬P g782 :=
  lastNode D _ [0,1,2,4,6] [1,2,4,6] true true (by decide) (by decide) (by decide)
def g783 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,7),(7,6),(7,7),(8,0)}
theorem n783 {P : G→Prop} (D : Theory P) : ¬P g783 :=
  lastNode D _ [0,1,3,6] [1,3,6] false false (by decide) (by decide) (by decide)
def g784 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,4),(6,5),(7,2),(7,7),(8,1)}
theorem n784 {P : G→Prop} (D : Theory P) : ¬P g784 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g785 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,6),(6,3),(6,4),(7,2),(7,7),(8,0)}
theorem n785 {P : G→Prop} (D : Theory P) : ¬P g785 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g786 : G := {(1,8),(2,7),(3,4),(4,3),(5,4),(5,6),(6,1),(6,5),(7,2),(7,7),(8,0)}
theorem n786 {P : G→Prop} (D : Theory P) : ¬P g786 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g787 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,4),(6,5),(7,2),(7,7),(8,0)}
theorem n787 {P : G→Prop} (D : Theory P) : ¬P g787 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g788 : G := {(1,8),(2,7),(3,4),(4,3),(5,4),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0)}
theorem n788 {P : G→Prop} (D : Theory P) : ¬P g788 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g789 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,6),(7,2),(7,7),(8,1)}
theorem n789 {P : G→Prop} (D : Theory P) : ¬P g789 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g790 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,4),(6,4),(6,6),(7,2),(7,7),(8,0)}
theorem n790 {P : G→Prop} (D : Theory P) : ¬P g790 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g791 : G := {(1,8),(2,7),(3,4),(4,3),(5,1),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0)}
theorem n791 {P : G→Prop} (D : Theory P) : ¬P g791 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g792 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0)}
theorem n792 {P : G→Prop} (D : Theory P) : ¬P g792 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g793 : G := {(1,8),(2,5),(3,6),(4,7),(5,2),(5,5),(6,3),(6,6),(7,4),(7,7),(8,0)}
theorem n793 {P : G→Prop} (D : Theory P) : ¬P g793 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g794 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,5),(7,1),(7,4),(8,6)}
theorem n794 {P : G→Prop} (D : Theory P) : ¬P g794 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g795 : G := {(0,8),(1,0),(2,4),(3,5),(4,2),(5,3),(6,4),(6,7),(7,5),(7,6),(8,1)}
theorem n795 {P : G→Prop} (D : Theory P) : ¬P g795 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g796 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(5,8),(6,1),(7,0),(7,6),(8,4)}
theorem n796 {P : G→Prop} (D : Theory P) : ¬P g796 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g797 : G := {(0,8),(1,0),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,5),(8,1)}
theorem n797 {P : G→Prop} (D : Theory P) : ¬P g797 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g798 : G := {(0,8),(1,0),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,4),(8,1)}
theorem n798 {P : G→Prop} (D : Theory P) : ¬P g798 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g799 : G := {(0,8),(1,5),(2,3),(3,2),(4,7),(5,1),(6,0),(6,4),(7,4),(7,5),(8,6)}
theorem n799 {P : G→Prop} (D : Theory P) : ¬P g799 :=
  lastNode D _ [0,1,2,6,7] [1,2,7] true false (by decide) (by decide) (by decide)
def g800 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,2),(7,5),(8,1)}
theorem n800 {P : G→Prop} (D : Theory P) : ¬P g800 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g801 : G := {(0,4),(1,6),(2,3),(3,2),(4,5),(4,8),(5,7),(6,1),(7,5),(7,6),(8,0)}
theorem n801 {P : G→Prop} (D : Theory P) : ¬P g801 :=
  lastNode D _ [0,1,2,4,7] [1,2,7] true false (by decide) (by decide) (by decide)
def g802 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,4),(7,5),(7,7),(8,0)}
theorem n802 {P : G→Prop} (D : Theory P) : ¬P g802 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g803 : G := {(1,5),(1,8),(2,5),(3,4),(4,3),(5,2),(6,4),(6,7),(7,6),(7,7),(8,0)}
theorem n803 {P : G→Prop} (D : Theory P) : ¬P g803 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g804 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,7),(7,1),(7,5),(8,0)}
theorem n804 {P : G→Prop} (D : Theory P) : ¬P g804 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g805 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,7),(6,4),(6,5),(7,2),(7,6),(8,0)}
theorem n805 {P : G→Prop} (D : Theory P) : ¬P g805 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g806 : G := {(1,5),(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,4),(8,0)}
theorem n806 {P : G→Prop} (D : Theory P) : ¬P g806 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g807 : G := {(1,8),(2,6),(3,4),(4,3),(5,4),(5,7),(6,2),(6,7),(7,1),(7,5),(8,0)}
theorem n807 {P : G→Prop} (D : Theory P) : ¬P g807 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g808 : G := {(1,8),(2,4),(3,6),(4,2),(5,3),(5,7),(6,3),(6,4),(7,1),(7,5),(8,0)}
theorem n808 {P : G→Prop} (D : Theory P) : ¬P g808 :=
  lastNode D _ [0,1,2,3,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g809 : G := {(1,5),(2,3),(3,2),(4,7),(4,8),(5,1),(6,5),(6,7),(7,4),(7,6),(8,0)}
theorem n809 {P : G→Prop} (D : Theory P) : ¬P g809 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g810 : G := {(0,8),(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,0)}
theorem n810 {P : G→Prop} (D : Theory P) : ¬P g810 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g811 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(6,8),(7,5),(7,6),(8,0)}
theorem n811 {P : G→Prop} (D : Theory P) : ¬P g811 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g812 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,4),(7,6),(8,1)}
theorem n812 {P : G→Prop} (D : Theory P) : ¬P g812 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g813 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,4),(8,1)}
theorem n813 {P : G→Prop} (D : Theory P) : ¬P g813 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g814 : G := {(0,6),(1,5),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,4),(7,6),(8,0)}
theorem n814 {P : G→Prop} (D : Theory P) : ¬P g814 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g815 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,7),(6,1),(6,5),(7,2),(7,4),(8,0)}
theorem n815 {P : G→Prop} (D : Theory P) : ¬P g815 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
