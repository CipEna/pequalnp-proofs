import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g576 : G := {(0,8),(1,7),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,4),(8,0)}
theorem n576 {P : G→Prop} (D : Theory P) : ¬P g576 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g577 : G := {(0,8),(1,5),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,4),(8,0)}
theorem n577 {P : G→Prop} (D : Theory P) : ¬P g577 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g578 : G := {(0,6),(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,4),(7,5),(8,1)}
theorem n578 {P : G→Prop} (D : Theory P) : ¬P g578 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g579 : G := {(0,8),(1,5),(2,5),(3,4),(4,3),(5,2),(6,4),(6,7),(7,1),(7,6),(8,0)}
theorem n579 {P : G→Prop} (D : Theory P) : ¬P g579 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g580 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,0),(8,1)}
theorem n580 {P : G→Prop} (D : Theory P) : ¬P g580 :=
  lastNode D _ [0,1,2,3,6] [0,1,2,3] true true (by decide) (by decide) (by decide)
def g581 : G := {(0,8),(1,6),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,5),(8,0),(8,1)}
theorem n581 {P : G→Prop} (D : Theory P) : ¬P g581 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g582 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,7),(8,0),(8,1)}
theorem n582 {P : G→Prop} (D : Theory P) : ¬P g582 :=
  lastNode D _ [0,1,2,4,6] [0,1,2,4] true true (by decide) (by decide) (by decide)
def g583 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,0),(8,1)}
theorem n583 {P : G→Prop} (D : Theory P) : ¬P g583 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g584 : G := {(0,8),(1,5),(2,6),(3,4),(4,3),(5,1),(6,2),(7,5),(7,6),(8,0),(8,7)}
theorem n584 {P : G→Prop} (D : Theory P) : ¬P g584 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g585 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(7,5),(7,6),(8,0),(8,7)}
theorem n585 {P : G→Prop} (D : Theory P) : ¬P g585 :=
  lastNode D _ [0,1,3,5,7] [0,1,3,7] true true (by decide) (by decide) (by decide)
def g586 : G := {(0,8),(1,6),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,5),(7,7),(8,0)}
theorem n586 {P : G→Prop} (D : Theory P) : ¬P g586 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g587 : G := {(0,8),(1,5),(2,6),(3,5),(4,7),(5,3),(6,2),(6,4),(7,4),(7,7),(8,0)}
theorem n587 {P : G→Prop} (D : Theory P) : ¬P g587 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g588 : G := {(0,8),(1,5),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,0)}
theorem n588 {P : G→Prop} (D : Theory P) : ¬P g588 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g589 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,0)}
theorem n589 {P : G→Prop} (D : Theory P) : ¬P g589 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g590 : G := {(0,6),(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,7),(8,1)}
theorem n590 {P : G→Prop} (D : Theory P) : ¬P g590 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g591 : G := {(0,8),(1,5),(2,5),(3,4),(4,3),(5,2),(6,1),(6,7),(7,6),(7,7),(8,0)}
theorem n591 {P : G→Prop} (D : Theory P) : ¬P g591 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g592 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,2),(6,3),(7,1),(7,5),(8,0)}
theorem n592 {P : G→Prop} (D : Theory P) : ¬P g592 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g593 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,0),(6,5),(7,2),(7,5),(8,0)}
theorem n593 {P : G→Prop} (D : Theory P) : ¬P g593 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g594 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,4),(8,0)}
theorem n594 {P : G→Prop} (D : Theory P) : ¬P g594 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g595 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,2),(6,5),(7,1),(7,5),(8,0)}
theorem n595 {P : G→Prop} (D : Theory P) : ¬P g595 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g596 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,5),(8,0)}
theorem n596 {P : G→Prop} (D : Theory P) : ¬P g596 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g597 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(7,2),(7,6),(8,0)}
theorem n597 {P : G→Prop} (D : Theory P) : ¬P g597 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g598 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,0)}
theorem n598 {P : G→Prop} (D : Theory P) : ¬P g598 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g599 : G := {(0,8),(2,7),(3,4),(4,3),(5,4),(5,6),(6,1),(6,5),(7,2),(7,7),(8,0)}
theorem n599 {P : G→Prop} (D : Theory P) : ¬P g599 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g600 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,6),(6,3),(6,4),(7,2),(7,7),(8,1)}
theorem n600 {P : G→Prop} (D : Theory P) : ¬P g600 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g601 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,4),(6,5),(7,2),(7,7),(8,0)}
theorem n601 {P : G→Prop} (D : Theory P) : ¬P g601 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g602 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,0),(8,1)}
theorem n602 {P : G→Prop} (D : Theory P) : ¬P g602 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g603 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,4),(6,5),(7,2),(7,7),(8,1)}
theorem n603 {P : G→Prop} (D : Theory P) : ¬P g603 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g604 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(5,4),(6,6),(7,1),(7,7),(8,0)}
theorem n604 {P : G→Prop} (D : Theory P) : ¬P g604 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g605 : G := {(1,8),(2,7),(3,4),(4,3),(5,4),(5,6),(6,5),(6,6),(7,2),(7,7),(8,1)}
theorem n605 {P : G→Prop} (D : Theory P) : ¬P g605 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g606 : G := {(0,8),(2,7),(3,4),(4,3),(5,1),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0)}
theorem n606 {P : G→Prop} (D : Theory P) : ¬P g606 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g607 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,4),(6,4),(6,6),(7,2),(7,7),(8,1)}
theorem n607 {P : G→Prop} (D : Theory P) : ¬P g607 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g608 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0)}
theorem n608 {P : G→Prop} (D : Theory P) : ¬P g608 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g609 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,0),(8,1)}
theorem n609 {P : G→Prop} (D : Theory P) : ¬P g609 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g610 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,6),(7,2),(7,7),(8,1)}
theorem n610 {P : G→Prop} (D : Theory P) : ¬P g610 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g611 : G := {(0,8),(1,6),(2,7),(3,4),(4,3),(5,5),(6,1),(6,6),(7,2),(7,7),(8,0)}
theorem n611 {P : G→Prop} (D : Theory P) : ¬P g611 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g612 : G := {(1,8),(2,5),(3,6),(4,7),(5,2),(5,5),(6,3),(6,6),(7,4),(7,7),(8,1)}
theorem n612 {P : G→Prop} (D : Theory P) : ¬P g612 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g613 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,6),(7,7),(8,0),(8,1)}
theorem n613 {P : G→Prop} (D : Theory P) : ¬P g613 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g614 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,5),(7,7),(8,0),(8,1)}
theorem n614 {P : G→Prop} (D : Theory P) : ¬P g614 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g615 : G := {(0,8),(1,4),(2,3),(3,2),(4,1),(5,4),(5,7),(6,6),(7,5),(7,7),(8,0)}
theorem n615 {P : G→Prop} (D : Theory P) : ¬P g615 :=
  lastNode D _ [0,1,2,5,6] [1,2,5] true false (by decide) (by decide) (by decide)
def g616 : G := {(0,8),(1,5),(2,3),(3,2),(4,7),(5,1),(5,4),(6,6),(7,4),(7,7),(8,0)}
theorem n616 {P : G→Prop} (D : Theory P) : ¬P g616 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g617 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,7),(6,5),(6,6),(7,5),(7,7),(8,0)}
theorem n617 {P : G→Prop} (D : Theory P) : ¬P g617 :=
  lastNode D _ [0,1,3,5] [1,3,5,6] true false (by decide) (by decide) (by decide)
def g618 : G := {(0,5),(0,8),(1,2),(2,1),(3,4),(4,3),(5,7),(6,6),(7,5),(7,7),(8,0)}
theorem n618 {P : G→Prop} (D : Theory P) : ¬P g618 :=
  lastNode D _ [1,3,5,6] [1,3,5] false false (by decide) (by decide) (by decide)
def g619 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,6),(7,1),(7,7),(8,0)}
theorem n619 {P : G→Prop} (D : Theory P) : ¬P g619 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g620 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(5,6),(6,1),(6,4),(7,7),(8,0)}
theorem n620 {P : G→Prop} (D : Theory P) : ¬P g620 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g621 : G := {(0,5),(0,8),(1,4),(2,3),(3,2),(4,1),(5,6),(6,4),(6,5),(7,7),(8,0)}
theorem n621 {P : G→Prop} (D : Theory P) : ¬P g621 :=
  lastNode D _ [0,1,2,6,7] [1,2,6] true false (by decide) (by decide) (by decide)
def g622 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,6),(6,1),(6,4),(7,7),(8,0)}
theorem n622 {P : G→Prop} (D : Theory P) : ¬P g622 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g623 : G := {(0,8),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,4),(7,7),(8,0)}
theorem n623 {P : G→Prop} (D : Theory P) : ¬P g623 :=
  lastNode D _ [0,1,2,6,7] [1,2,6] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
