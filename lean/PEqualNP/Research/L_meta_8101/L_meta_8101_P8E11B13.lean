import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g624 : G := {(0,8),(1,6),(2,4),(3,5),(4,2),(5,3),(5,4),(6,1),(6,3),(7,7),(8,0)}
theorem n624 {P : G→Prop} (D : Theory P) : ¬P g624 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g625 : G := {(0,8),(1,3),(2,4),(3,1),(4,2),(5,3),(5,6),(6,4),(6,5),(7,7),(8,0)}
theorem n625 {P : G→Prop} (D : Theory P) : ¬P g625 :=
  lastNode D _ [0,1,2,5,7] [1,2,5] true false (by decide) (by decide) (by decide)
def g626 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,4),(7,7),(8,0)}
theorem n626 {P : G→Prop} (D : Theory P) : ¬P g626 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g627 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,5),(7,4),(7,7),(8,0)}
theorem n627 {P : G→Prop} (D : Theory P) : ¬P g627 :=
  lastNode D _ [0,1,2,5,7] [1,2,5] true false (by decide) (by decide) (by decide)
def g628 : G := {(0,6),(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(7,5),(7,7),(8,0)}
theorem n628 {P : G→Prop} (D : Theory P) : ¬P g628 :=
  lastNode D _ [0,1,3,5] [1,3,5,7] true false (by decide) (by decide) (by decide)
def g629 : G := {(0,8),(2,6),(3,4),(4,3),(5,4),(5,7),(6,2),(6,7),(7,1),(7,5),(8,0)}
theorem n629 {P : G→Prop} (D : Theory P) : ¬P g629 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g630 : G := {(0,8),(2,7),(3,4),(4,3),(5,6),(5,7),(6,1),(6,5),(7,2),(7,4),(8,0)}
theorem n630 {P : G→Prop} (D : Theory P) : ¬P g630 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g631 : G := {(0,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,7),(7,1),(7,5),(8,0)}
theorem n631 {P : G→Prop} (D : Theory P) : ¬P g631 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g632 : G := {(1,7),(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,0),(7,6),(8,1)}
theorem n632 {P : G→Prop} (D : Theory P) : ¬P g632 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g633 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,4),(7,5),(7,7),(8,1)}
theorem n633 {P : G→Prop} (D : Theory P) : ¬P g633 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g634 : G := {(1,5),(1,8),(2,5),(3,4),(4,3),(5,2),(6,4),(6,7),(7,6),(7,7),(8,1)}
theorem n634 {P : G→Prop} (D : Theory P) : ¬P g634 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g635 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,7),(6,4),(6,5),(7,2),(7,6),(8,1)}
theorem n635 {P : G→Prop} (D : Theory P) : ¬P g635 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g636 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,5),(8,0),(8,1)}
theorem n636 {P : G→Prop} (D : Theory P) : ¬P g636 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g637 : G := {(1,5),(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,4),(8,1)}
theorem n637 {P : G→Prop} (D : Theory P) : ¬P g637 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g638 : G := {(1,8),(2,4),(3,5),(4,2),(5,3),(6,4),(6,7),(7,5),(7,6),(8,0),(8,1)}
theorem n638 {P : G→Prop} (D : Theory P) : ¬P g638 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g639 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,4),(8,0),(8,1)}
theorem n639 {P : G→Prop} (D : Theory P) : ¬P g639 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g640 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,2),(7,5),(8,0),(8,1)}
theorem n640 {P : G→Prop} (D : Theory P) : ¬P g640 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g641 : G := {(0,8),(2,4),(3,6),(4,2),(5,3),(5,7),(6,3),(6,4),(7,1),(7,5),(8,0)}
theorem n641 {P : G→Prop} (D : Theory P) : ¬P g641 :=
  lastNode D _ [0,1,2,3,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g642 : G := {(0,8),(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,1)}
theorem n642 {P : G→Prop} (D : Theory P) : ¬P g642 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g643 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(6,8),(7,5),(7,6),(8,1)}
theorem n643 {P : G→Prop} (D : Theory P) : ¬P g643 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g644 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,4),(7,6),(8,0)}
theorem n644 {P : G→Prop} (D : Theory P) : ¬P g644 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g645 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,4),(8,0)}
theorem n645 {P : G→Prop} (D : Theory P) : ¬P g645 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g646 : G := {(0,6),(1,5),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,4),(7,6),(8,1)}
theorem n646 {P : G→Prop} (D : Theory P) : ¬P g646 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g647 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(8,0)}
theorem n647 {P : G→Prop} (D : Theory P) : ¬P g647 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g648 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,0)}
theorem n648 {P : G→Prop} (D : Theory P) : ¬P g648 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g649 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,0),(7,6),(8,0)}
theorem n649 {P : G→Prop} (D : Theory P) : ¬P g649 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g650 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,0)}
theorem n650 {P : G→Prop} (D : Theory P) : ¬P g650 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g651 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(6,8),(7,1),(8,0)}
theorem n651 {P : G→Prop} (D : Theory P) : ¬P g651 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g652 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,6),(7,7),(8,0)}
theorem n652 {P : G→Prop} (D : Theory P) : ¬P g652 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g653 : G := {(0,6),(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,7),(8,7)}
theorem n653 {P : G→Prop} (D : Theory P) : ¬P g653 :=
  lastNode D _ [0,1,2,3,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g654 : G := {(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(7,6),(8,0)}
theorem n654 {P : G→Prop} (D : Theory P) : ¬P g654 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g655 : G := {(0,7),(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,6),(8,0)}
theorem n655 {P : G→Prop} (D : Theory P) : ¬P g655 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g656 : G := {(1,5),(2,3),(3,2),(4,6),(4,8),(5,1),(5,8),(6,7),(7,4),(7,6),(8,0)}
theorem n656 {P : G→Prop} (D : Theory P) : ¬P g656 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g657 : G := {(0,8),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0)}
theorem n657 {P : G→Prop} (D : Theory P) : ¬P g657 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g658 : G := {(0,8),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,0)}
theorem n658 {P : G→Prop} (D : Theory P) : ¬P g658 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g659 : G := {(0,8),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(8,0),(8,6)}
theorem n659 {P : G→Prop} (D : Theory P) : ¬P g659 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g660 : G := {(0,8),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,0)}
theorem n660 {P : G→Prop} (D : Theory P) : ¬P g660 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g661 : G := {(1,5),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,0)}
theorem n661 {P : G→Prop} (D : Theory P) : ¬P g661 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g662 : G := {(1,7),(2,6),(3,5),(4,5),(4,8),(5,3),(6,2),(6,7),(7,1),(7,4),(8,0)}
theorem n662 {P : G→Prop} (D : Theory P) : ¬P g662 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g663 : G := {(0,4),(1,7),(2,6),(3,5),(4,6),(4,8),(5,3),(6,2),(7,1),(7,5),(8,0)}
theorem n663 {P : G→Prop} (D : Theory P) : ¬P g663 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g664 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,5),(8,0)}
theorem n664 {P : G→Prop} (D : Theory P) : ¬P g664 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g665 : G := {(1,6),(1,8),(2,6),(3,5),(4,7),(4,8),(5,3),(6,2),(7,4),(7,5),(8,0)}
theorem n665 {P : G→Prop} (D : Theory P) : ¬P g665 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g666 : G := {(1,5),(2,4),(3,5),(3,8),(4,2),(5,1),(6,4),(6,7),(7,3),(7,6),(8,0)}
theorem n666 {P : G→Prop} (D : Theory P) : ¬P g666 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g667 : G := {(0,6),(1,7),(2,6),(3,5),(4,5),(4,8),(5,3),(6,2),(7,1),(7,4),(8,0)}
theorem n667 {P : G→Prop} (D : Theory P) : ¬P g667 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g668 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0)}
theorem n668 {P : G→Prop} (D : Theory P) : ¬P g668 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g669 : G := {(0,7),(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(7,1),(7,5),(8,0)}
theorem n669 {P : G→Prop} (D : Theory P) : ¬P g669 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g670 : G := {(0,6),(1,5),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,0)}
theorem n670 {P : G→Prop} (D : Theory P) : ¬P g670 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g671 : G := {(0,6),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0)}
theorem n671 {P : G→Prop} (D : Theory P) : ¬P g671 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
