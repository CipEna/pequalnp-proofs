import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g672 : G := {(0,6),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,0)}
theorem n672 {P : G→Prop} (D : Theory P) : ¬P g672 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g673 : G := {(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(6,8),(7,1),(7,5),(8,0)}
theorem n673 {P : G→Prop} (D : Theory P) : ¬P g673 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g674 : G := {(0,6),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,1),(7,8),(8,0)}
theorem n674 {P : G→Prop} (D : Theory P) : ¬P g674 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g675 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,0)}
theorem n675 {P : G→Prop} (D : Theory P) : ¬P g675 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g676 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,0),(8,6)}
theorem n676 {P : G→Prop} (D : Theory P) : ¬P g676 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g677 : G := {(1,7),(2,6),(3,5),(4,5),(4,8),(5,3),(6,2),(6,4),(7,1),(7,7),(8,0)}
theorem n677 {P : G→Prop} (D : Theory P) : ¬P g677 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g678 : G := {(0,5),(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(7,1),(7,7),(8,0)}
theorem n678 {P : G→Prop} (D : Theory P) : ¬P g678 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g679 : G := {(1,5),(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,0)}
theorem n679 {P : G→Prop} (D : Theory P) : ¬P g679 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g680 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,0)}
theorem n680 {P : G→Prop} (D : Theory P) : ¬P g680 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g681 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,7),(8,0)}
theorem n681 {P : G→Prop} (D : Theory P) : ¬P g681 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g682 : G := {(1,7),(2,6),(3,5),(4,7),(4,8),(5,3),(6,2),(6,4),(7,1),(7,5),(8,0)}
theorem n682 {P : G→Prop} (D : Theory P) : ¬P g682 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g683 : G := {(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(6,7),(7,1),(7,5),(8,0)}
theorem n683 {P : G→Prop} (D : Theory P) : ¬P g683 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g684 : G := {(0,5),(1,7),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(7,1),(7,6),(8,0)}
theorem n684 {P : G→Prop} (D : Theory P) : ¬P g684 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g685 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,6),(7,7),(8,0)}
theorem n685 {P : G→Prop} (D : Theory P) : ¬P g685 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g686 : G := {(1,7),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,5),(7,6),(8,0)}
theorem n686 {P : G→Prop} (D : Theory P) : ¬P g686 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g687 : G := {(1,7),(1,8),(2,6),(3,5),(4,7),(5,3),(6,2),(6,4),(7,4),(7,5),(8,0)}
theorem n687 {P : G→Prop} (D : Theory P) : ¬P g687 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g688 : G := {(1,7),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,6),(8,0),(8,5)}
theorem n688 {P : G→Prop} (D : Theory P) : ¬P g688 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g689 : G := {(0,6),(1,7),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,0)}
theorem n689 {P : G→Prop} (D : Theory P) : ¬P g689 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g690 : G := {(1,5),(2,3),(3,2),(4,7),(4,8),(5,1),(6,4),(6,7),(7,5),(7,6),(8,0)}
theorem n690 {P : G→Prop} (D : Theory P) : ¬P g690 :=
  lastNode D _ [0,1,2,4,6] [1,2,6] true false (by decide) (by decide) (by decide)
def g691 : G := {(0,8),(1,5),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1)}
theorem n691 {P : G→Prop} (D : Theory P) : ¬P g691 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g692 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,7),(6,4),(6,5),(7,1),(7,2),(8,0)}
theorem n692 {P : G→Prop} (D : Theory P) : ¬P g692 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g693 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,7),(6,3),(6,4),(7,1),(7,2),(8,0)}
theorem n693 {P : G→Prop} (D : Theory P) : ¬P g693 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g694 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,0),(7,2),(8,1)}
theorem n694 {P : G→Prop} (D : Theory P) : ¬P g694 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g695 : G := {(1,7),(2,3),(3,2),(4,5),(4,8),(5,6),(6,5),(6,7),(7,1),(7,4),(8,0)}
theorem n695 {P : G→Prop} (D : Theory P) : ¬P g695 :=
  lastNode D _ [0,1,2,4,5] [1,2,4] true false (by decide) (by decide) (by decide)
def g696 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,6),(6,1),(6,3),(7,2),(7,7),(8,0)}
theorem n696 {P : G→Prop} (D : Theory P) : ¬P g696 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g697 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,1),(6,2),(7,5),(7,7),(8,0)}
theorem n697 {P : G→Prop} (D : Theory P) : ¬P g697 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g698 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,0),(7,2),(8,1)}
theorem n698 {P : G→Prop} (D : Theory P) : ¬P g698 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g699 : G := {(1,7),(2,6),(3,5),(4,6),(4,8),(5,3),(5,8),(6,2),(7,1),(7,4),(8,0)}
theorem n699 {P : G→Prop} (D : Theory P) : ¬P g699 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g700 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,0),(7,2),(8,1)}
theorem n700 {P : G→Prop} (D : Theory P) : ¬P g700 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g701 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,5),(7,1),(7,2),(8,0)}
theorem n701 {P : G→Prop} (D : Theory P) : ¬P g701 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g702 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,0),(8,5)}
theorem n702 {P : G→Prop} (D : Theory P) : ¬P g702 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g703 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,0),(8,6)}
theorem n703 {P : G→Prop} (D : Theory P) : ¬P g703 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g704 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,7),(7,1),(7,2),(8,0)}
theorem n704 {P : G→Prop} (D : Theory P) : ¬P g704 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g705 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,0),(7,2),(8,1)}
theorem n705 {P : G→Prop} (D : Theory P) : ¬P g705 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g706 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,0),(8,7)}
theorem n706 {P : G→Prop} (D : Theory P) : ¬P g706 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g707 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,1),(6,3),(7,2),(7,7),(8,0)}
theorem n707 {P : G→Prop} (D : Theory P) : ¬P g707 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g708 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,7),(6,1),(6,3),(7,2),(7,4),(8,0)}
theorem n708 {P : G→Prop} (D : Theory P) : ¬P g708 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g709 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,4),(6,5),(7,0),(7,2),(8,1)}
theorem n709 {P : G→Prop} (D : Theory P) : ¬P g709 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g710 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,6),(6,3),(6,7),(7,1),(7,2),(8,0)}
theorem n710 {P : G→Prop} (D : Theory P) : ¬P g710 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g711 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,0),(7,2),(8,1)}
theorem n711 {P : G→Prop} (D : Theory P) : ¬P g711 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g712 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,2),(8,0),(8,7)}
theorem n712 {P : G→Prop} (D : Theory P) : ¬P g712 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g713 : G := {(1,7),(2,5),(3,4),(3,8),(4,6),(5,2),(6,4),(6,5),(7,1),(7,3),(8,0)}
theorem n713 {P : G→Prop} (D : Theory P) : ¬P g713 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g714 : G := {(1,8),(2,6),(3,4),(4,3),(5,4),(5,7),(6,1),(6,2),(7,5),(7,7),(8,0)}
theorem n714 {P : G→Prop} (D : Theory P) : ¬P g714 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g715 : G := {(0,8),(1,7),(2,4),(3,5),(4,2),(5,3),(6,4),(6,5),(7,0),(7,1),(8,6)}
theorem n715 {P : G→Prop} (D : Theory P) : ¬P g715 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g716 : G := {(0,8),(1,5),(2,7),(3,6),(4,5),(5,4),(6,3),(6,4),(7,0),(7,2),(8,1)}
theorem n716 {P : G→Prop} (D : Theory P) : ¬P g716 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g717 : G := {(0,6),(1,7),(2,3),(3,2),(4,5),(4,8),(5,6),(6,5),(7,1),(7,4),(8,0)}
theorem n717 {P : G→Prop} (D : Theory P) : ¬P g717 :=
  lastNode D _ [0,1,2,4,5] [1,2,4] true false (by decide) (by decide) (by decide)
def g718 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1),(8,7)}
theorem n718 {P : G→Prop} (D : Theory P) : ¬P g718 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g719 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,4),(6,5),(7,0),(7,1),(8,6)}
theorem n719 {P : G→Prop} (D : Theory P) : ¬P g719 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
