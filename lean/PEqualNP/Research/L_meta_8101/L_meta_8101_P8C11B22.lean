import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1056 : G := {(1,6),(2,4),(3,5),(4,2),(5,3),(6,0),(6,1),(7,4),(7,7),(8,5),(8,8)}
theorem n1056 {P : G→Prop} (D : Theory P) : ¬P g1056 :=
  lastNode D _ [0,1,2,3,7,8] [0,1] (by decide) (by decide) (by decide)
def g1057 : G := {(0,6),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(7,5),(7,7),(8,4),(8,8)}
theorem n1057 {P : G→Prop} (D : Theory P) : ¬P g1057 :=
  lastNode D _ [0,1,2,4,7,8] [0,1] (by decide) (by decide) (by decide)
def g1058 : G := {(1,5),(2,3),(3,2),(4,8),(5,1),(6,5),(6,6),(7,4),(7,7),(8,4),(8,8)}
theorem n1058 {P : G→Prop} (D : Theory P) : ¬P g1058 :=
  lastNode D _ [0,1,2,4,6,7] [0,1] (by decide) (by decide) (by decide)
def g1059 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,4),(7,5),(7,7),(8,3),(8,8)}
theorem n1059 {P : G→Prop} (D : Theory P) : ¬P g1059 :=
  lastNode D _ [0,1,2,3,7,8] [0,1] (by decide) (by decide) (by decide)
def g1060 : G := {(1,2),(2,1),(3,6),(4,5),(5,4),(6,3),(6,5),(7,4),(7,7),(8,3),(8,8)}
theorem n1060 {P : G→Prop} (D : Theory P) : ¬P g1060 :=
  lastNode D _ [0,1,3,4,7,8] [0,1] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
