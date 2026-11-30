import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g720 : G := {(0,8),(1,5),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,7),(8,1)}
theorem n720 {P : G→Prop} (D : Theory P) : ¬P g720 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g721 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,0),(7,1),(8,6)}
theorem n721 {P : G→Prop} (D : Theory P) : ¬P g721 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g722 : G := {(0,8),(1,5),(2,6),(3,4),(4,3),(5,7),(6,0),(6,2),(7,5),(7,7),(8,1)}
theorem n722 {P : G→Prop} (D : Theory P) : ¬P g722 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g723 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,7),(8,1)}
theorem n723 {P : G→Prop} (D : Theory P) : ¬P g723 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g724 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,1),(6,3),(7,2),(7,7),(8,0),(8,6)}
theorem n724 {P : G→Prop} (D : Theory P) : ¬P g724 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g725 : G := {(1,8),(2,6),(3,5),(4,7),(5,3),(5,4),(6,1),(6,2),(7,4),(7,7),(8,0)}
theorem n725 {P : G→Prop} (D : Theory P) : ¬P g725 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g726 : G := {(1,8),(2,6),(3,7),(4,5),(5,1),(5,4),(6,2),(6,6),(7,3),(7,7),(8,0)}
theorem n726 {P : G→Prop} (D : Theory P) : ¬P g726 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g727 : G := {(1,6),(2,3),(3,2),(4,5),(4,8),(5,7),(6,1),(6,4),(7,5),(7,7),(8,0)}
theorem n727 {P : G→Prop} (D : Theory P) : ¬P g727 :=
  lastNode D _ [0,1,2,4,5] [1,2,4] true false (by decide) (by decide) (by decide)
def g728 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,0),(7,5),(8,1)}
theorem n728 {P : G→Prop} (D : Theory P) : ¬P g728 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g729 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,0),(7,6),(8,1)}
theorem n729 {P : G→Prop} (D : Theory P) : ¬P g729 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g730 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,0),(6,7),(7,0),(7,6),(8,1)}
theorem n730 {P : G→Prop} (D : Theory P) : ¬P g730 :=
  lastNode D _ [0,1,2,4,6] [2,4,6] true false (by decide) (by decide) (by decide)
def g731 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,0),(7,2),(8,1)}
theorem n731 {P : G→Prop} (D : Theory P) : ¬P g731 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g732 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,0),(6,7),(7,6),(7,7),(8,1)}
theorem n732 {P : G→Prop} (D : Theory P) : ¬P g732 :=
  lastNode D _ [0,1,2,4,7] [0,2,4] true false (by decide) (by decide) (by decide)
def g733 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,0),(7,2),(8,0),(8,1)}
theorem n733 {P : G→Prop} (D : Theory P) : ¬P g733 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g734 : G := {(0,6),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,7),(7,7),(7,8),(8,0)}
theorem n734 {P : G→Prop} (D : Theory P) : ¬P g734 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g735 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,7),(6,5),(6,7),(7,0),(7,5),(8,6)}
theorem n735 {P : G→Prop} (D : Theory P) : ¬P g735 :=
  lastNode D _ [0,1,3,5,6] [0,1,3] true false (by decide) (by decide) (by decide)
def g736 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,0),(6,7),(7,0),(7,1),(8,6)}
theorem n736 {P : G→Prop} (D : Theory P) : ¬P g736 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g737 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,7),(7,5),(7,6),(8,0)}
theorem n737 {P : G→Prop} (D : Theory P) : ¬P g737 :=
  lastNode D _ [0,1,3,5,6] [1,3,5] true false (by decide) (by decide) (by decide)
def g738 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,1),(7,2),(8,0),(8,7)}
theorem n738 {P : G→Prop} (D : Theory P) : ¬P g738 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g739 : G := {(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(7,1),(7,5),(8,0),(8,7)}
theorem n739 {P : G→Prop} (D : Theory P) : ¬P g739 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g740 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,0),(6,1),(7,7),(8,6),(8,7)}
theorem n740 {P : G→Prop} (D : Theory P) : ¬P g740 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g741 : G := {(1,7),(2,3),(3,2),(4,5),(5,4),(6,0),(6,8),(7,1),(7,6),(8,0),(8,7)}
theorem n741 {P : G→Prop} (D : Theory P) : ¬P g741 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g742 : G := {(0,8),(1,5),(2,5),(3,4),(4,3),(5,2),(6,4),(6,7),(7,0),(7,6),(8,1)}
theorem n742 {P : G→Prop} (D : Theory P) : ¬P g742 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g743 : G := {(0,8),(1,5),(2,5),(3,4),(4,3),(5,2),(6,4),(6,7),(7,6),(7,7),(8,1)}
theorem n743 {P : G→Prop} (D : Theory P) : ¬P g743 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g744 : G := {(0,8),(1,7),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,4),(8,1)}
theorem n744 {P : G→Prop} (D : Theory P) : ¬P g744 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g745 : G := {(0,5),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,4),(7,7),(7,8),(8,0)}
theorem n745 {P : G→Prop} (D : Theory P) : ¬P g745 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g746 : G := {(0,8),(1,5),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,4),(8,1)}
theorem n746 {P : G→Prop} (D : Theory P) : ¬P g746 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g747 : G := {(0,6),(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,4),(7,5),(8,0)}
theorem n747 {P : G→Prop} (D : Theory P) : ¬P g747 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g748 : G := {(0,8),(1,5),(2,5),(3,4),(4,3),(5,2),(6,0),(6,7),(7,6),(7,7),(8,1)}
theorem n748 {P : G→Prop} (D : Theory P) : ¬P g748 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g749 : G := {(0,8),(1,6),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,5),(7,7),(8,1)}
theorem n749 {P : G→Prop} (D : Theory P) : ¬P g749 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g750 : G := {(0,5),(1,7),(2,5),(3,4),(4,3),(5,2),(6,6),(6,8),(7,1),(7,7),(8,0)}
theorem n750 {P : G→Prop} (D : Theory P) : ¬P g750 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g751 : G := {(0,8),(1,5),(2,6),(3,5),(4,7),(5,3),(6,2),(6,4),(7,4),(7,7),(8,1)}
theorem n751 {P : G→Prop} (D : Theory P) : ¬P g751 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g752 : G := {(0,8),(1,5),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,1)}
theorem n752 {P : G→Prop} (D : Theory P) : ¬P g752 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g753 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,1)}
theorem n753 {P : G→Prop} (D : Theory P) : ¬P g753 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g754 : G := {(0,6),(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,7),(8,0)}
theorem n754 {P : G→Prop} (D : Theory P) : ¬P g754 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g755 : G := {(0,4),(1,5),(2,3),(3,2),(4,0),(5,1),(6,4),(6,5),(7,7),(7,8),(8,6)}
theorem n755 {P : G→Prop} (D : Theory P) : ¬P g755 :=
  lastNode D _ [0,1,2,6,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g756 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(5,6),(6,4),(6,5),(7,7),(7,8),(8,0)}
theorem n756 {P : G→Prop} (D : Theory P) : ¬P g756 :=
  lastNode D _ [0,1,2,6,7] [1,2,6] true false (by decide) (by decide) (by decide)
def g757 : G := {(0,5),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,4),(7,7),(7,8),(8,0)}
theorem n757 {P : G→Prop} (D : Theory P) : ¬P g757 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g758 : G := {(0,1),(1,0),(2,3),(3,2),(4,5),(5,4),(6,4),(6,5),(7,7),(7,8),(8,6)}
theorem n758 {P : G→Prop} (D : Theory P) : ¬P g758 :=
  lastNode D _ [0,2,4,6] [0,2,7] false false (by decide) (by decide) (by decide)
def g759 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,7),(6,6),(6,8),(7,5),(7,7),(8,0)}
theorem n759 {P : G→Prop} (D : Theory P) : ¬P g759 :=
  lastNode D _ [0,1,3,5] [1,3,6] false false (by decide) (by decide) (by decide)
def g760 : G := {(0,8),(1,7),(2,6),(3,5),(4,7),(5,3),(6,2),(6,4),(7,1),(7,5),(8,4)}
theorem n760 {P : G→Prop} (D : Theory P) : ¬P g760 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g761 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,0),(6,5),(7,2),(7,5),(8,1)}
theorem n761 {P : G→Prop} (D : Theory P) : ¬P g761 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g762 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,4),(8,1)}
theorem n762 {P : G→Prop} (D : Theory P) : ¬P g762 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g763 : G := {(0,8),(1,7),(2,3),(3,2),(4,7),(5,6),(6,4),(6,5),(7,1),(7,5),(8,4)}
theorem n763 {P : G→Prop} (D : Theory P) : ¬P g763 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g764 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,5),(8,1)}
theorem n764 {P : G→Prop} (D : Theory P) : ¬P g764 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g765 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(7,2),(7,6),(8,1)}
theorem n765 {P : G→Prop} (D : Theory P) : ¬P g765 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g766 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1)}
theorem n766 {P : G→Prop} (D : Theory P) : ¬P g766 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g767 : G := {(1,6),(2,3),(3,2),(4,5),(5,4),(5,6),(6,1),(6,4),(7,7),(7,8),(8,0)}
theorem n767 {P : G→Prop} (D : Theory P) : ¬P g767 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
