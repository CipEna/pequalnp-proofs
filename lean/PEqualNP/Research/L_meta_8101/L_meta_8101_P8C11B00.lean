import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g0 : G := {(0,6),(1,7),(2,7),(3,8),(4,8),(5,6),(6,5),(7,1),(7,2),(8,3),(8,4)}
theorem n0 {P : G→Prop} (D : Theory P) : ¬P g0 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g1 : G := {(0,8),(1,8),(2,7),(3,6),(4,6),(5,4),(6,3),(7,2),(7,5),(8,0),(8,1)}
theorem n1 {P : G→Prop} (D : Theory P) : ¬P g1 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g2 : G := {(1,7),(2,7),(3,8),(4,8),(5,6),(6,0),(6,5),(7,1),(7,2),(8,3),(8,4)}
theorem n2 {P : G→Prop} (D : Theory P) : ¬P g2 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g3 : G := {(1,7),(2,8),(3,7),(4,6),(5,6),(6,4),(6,5),(7,3),(7,8),(8,0),(8,2)}
theorem n3 {P : G→Prop} (D : Theory P) : ¬P g3 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g4 : G := {(0,8),(1,8),(2,7),(3,7),(4,6),(5,6),(6,5),(7,2),(7,3),(8,1),(8,4)}
theorem n4 {P : G→Prop} (D : Theory P) : ¬P g4 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g5 : G := {(1,8),(2,8),(3,7),(4,6),(5,6),(6,5),(6,7),(7,3),(7,4),(8,1),(8,2)}
theorem n5 {P : G→Prop} (D : Theory P) : ¬P g5 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g6 : G := {(1,8),(2,7),(3,7),(4,8),(5,6),(6,4),(6,5),(7,2),(7,3),(8,0),(8,1)}
theorem n6 {P : G→Prop} (D : Theory P) : ¬P g6 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g7 : G := {(0,7),(1,7),(2,6),(3,5),(4,5),(5,4),(6,2),(6,3),(7,0),(7,1),(8,8)}
theorem n7 {P : G→Prop} (D : Theory P) : ¬P g7 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g8 : G := {(0,8),(1,8),(2,7),(3,7),(4,3),(5,6),(6,5),(7,2),(7,4),(8,0),(8,1)}
theorem n8 {P : G→Prop} (D : Theory P) : ¬P g8 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g9 : G := {(1,7),(2,8),(3,7),(4,6),(5,6),(6,4),(6,5),(7,0),(7,3),(8,2),(8,8)}
theorem n9 {P : G→Prop} (D : Theory P) : ¬P g9 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g10 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,1),(7,2),(8,5),(8,8)}
theorem n10 {P : G→Prop} (D : Theory P) : ¬P g10 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g11 : G := {(0,6),(1,6),(2,7),(3,7),(4,5),(5,4),(6,0),(6,1),(7,2),(7,3),(8,8)}
theorem n11 {P : G→Prop} (D : Theory P) : ¬P g11 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g12 : G := {(1,7),(2,6),(3,6),(4,5),(5,4),(5,7),(6,2),(6,3),(7,0),(7,1),(8,8)}
theorem n12 {P : G→Prop} (D : Theory P) : ¬P g12 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g13 : G := {(1,7),(2,6),(3,6),(4,5),(5,4),(6,2),(6,3),(7,0),(7,1),(8,7),(8,8)}
theorem n13 {P : G→Prop} (D : Theory P) : ¬P g13 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g14 : G := {(1,8),(2,6),(3,6),(4,5),(5,0),(5,4),(6,2),(6,3),(7,7),(8,1),(8,8)}
theorem n14 {P : G→Prop} (D : Theory P) : ¬P g14 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g15 : G := {(1,8),(2,6),(3,6),(4,7),(5,7),(6,2),(6,3),(7,4),(7,5),(8,1),(8,8)}
theorem n15 {P : G→Prop} (D : Theory P) : ¬P g15 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g16 : G := {(1,8),(2,8),(3,7),(4,6),(5,0),(6,4),(6,7),(7,3),(7,5),(8,1),(8,2)}
theorem n16 {P : G→Prop} (D : Theory P) : ¬P g16 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g17 : G := {(1,8),(2,8),(3,7),(4,6),(5,0),(6,4),(6,5),(7,0),(7,3),(8,1),(8,2)}
theorem n17 {P : G→Prop} (D : Theory P) : ¬P g17 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g18 : G := {(0,7),(1,7),(2,8),(3,6),(4,5),(5,4),(6,2),(6,3),(7,0),(7,1),(8,8)}
theorem n18 {P : G→Prop} (D : Theory P) : ¬P g18 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g19 : G := {(1,8),(2,7),(3,7),(4,6),(5,0),(6,4),(6,5),(7,2),(7,3),(8,1),(8,8)}
theorem n19 {P : G→Prop} (D : Theory P) : ¬P g19 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g20 : G := {(0,8),(1,8),(2,6),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0),(8,1)}
theorem n20 {P : G→Prop} (D : Theory P) : ¬P g20 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g21 : G := {(0,5),(1,8),(2,8),(3,7),(4,6),(5,7),(6,4),(7,3),(7,6),(8,1),(8,2)}
theorem n21 {P : G→Prop} (D : Theory P) : ¬P g21 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g22 : G := {(0,7),(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(7,0),(7,1),(8,2),(8,8)}
theorem n22 {P : G→Prop} (D : Theory P) : ¬P g22 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g23 : G := {(0,5),(1,8),(2,7),(3,7),(4,6),(5,6),(6,4),(7,2),(7,3),(8,1),(8,8)}
theorem n23 {P : G→Prop} (D : Theory P) : ¬P g23 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g24 : G := {(1,8),(2,8),(3,4),(4,3),(5,6),(6,5),(6,7),(7,0),(7,5),(8,1),(8,2)}
theorem n24 {P : G→Prop} (D : Theory P) : ¬P g24 :=
  lastNode D _ [0,1,2,3,5,7] [1,2] (by decide) (by decide) (by decide)
def g25 : G := {(1,8),(2,8),(3,7),(4,5),(5,4),(6,0),(6,5),(7,3),(7,4),(8,1),(8,2)}
theorem n25 {P : G→Prop} (D : Theory P) : ¬P g25 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g26 : G := {(0,8),(1,8),(2,6),(3,4),(4,3),(5,6),(6,5),(7,2),(7,5),(8,0),(8,1)}
theorem n26 {P : G→Prop} (D : Theory P) : ¬P g26 :=
  lastNode D _ [0,1,2,3,5,7] [0,1] (by decide) (by decide) (by decide)
def g27 : G := {(1,8),(2,8),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,5),(8,1),(8,2)}
theorem n27 {P : G→Prop} (D : Theory P) : ¬P g27 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g28 : G := {(0,8),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,0),(8,1)}
theorem n28 {P : G→Prop} (D : Theory P) : ¬P g28 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g29 : G := {(1,7),(2,7),(3,4),(4,3),(5,8),(6,0),(6,5),(7,1),(7,2),(8,5),(8,8)}
theorem n29 {P : G→Prop} (D : Theory P) : ¬P g29 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g30 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,1),(7,2),(8,0),(8,8)}
theorem n30 {P : G→Prop} (D : Theory P) : ¬P g30 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] (by decide) (by decide) (by decide)
def g31 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,2),(8,0),(8,8)}
theorem n31 {P : G→Prop} (D : Theory P) : ¬P g31 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g32 : G := {(1,8),(2,6),(3,6),(4,5),(5,4),(6,2),(6,3),(7,0),(7,7),(8,1),(8,8)}
theorem n32 {P : G→Prop} (D : Theory P) : ¬P g32 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g33 : G := {(0,6),(1,8),(2,8),(3,7),(4,5),(5,4),(6,7),(7,3),(7,6),(8,1),(8,2)}
theorem n33 {P : G→Prop} (D : Theory P) : ¬P g33 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g34 : G := {(1,0),(2,7),(3,8),(4,6),(5,6),(6,4),(6,5),(7,2),(7,7),(8,3),(8,8)}
theorem n34 {P : G→Prop} (D : Theory P) : ¬P g34 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g35 : G := {(1,8),(2,7),(3,7),(4,5),(5,4),(6,0),(6,5),(7,2),(7,3),(8,1),(8,8)}
theorem n35 {P : G→Prop} (D : Theory P) : ¬P g35 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g36 : G := {(1,8),(2,8),(3,5),(4,0),(5,3),(6,5),(6,7),(7,4),(7,6),(8,1),(8,2)}
theorem n36 {P : G→Prop} (D : Theory P) : ¬P g36 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g37 : G := {(1,7),(2,7),(3,4),(4,3),(5,4),(5,6),(6,0),(6,5),(7,1),(7,2),(8,8)}
theorem n37 {P : G→Prop} (D : Theory P) : ¬P g37 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g38 : G := {(0,6),(1,6),(2,5),(3,4),(4,3),(5,2),(5,4),(6,0),(6,1),(7,7),(8,8)}
theorem n38 {P : G→Prop} (D : Theory P) : ¬P g38 :=
  lastNode D _ [0,1,2,3,7,8] [0,1] (by decide) (by decide) (by decide)
def g39 : G := {(0,6),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,5),(8,8)}
theorem n39 {P : G→Prop} (D : Theory P) : ¬P g39 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g40 : G := {(0,5),(1,8),(2,6),(3,6),(4,5),(5,4),(6,2),(6,3),(7,7),(8,1),(8,8)}
theorem n40 {P : G→Prop} (D : Theory P) : ¬P g40 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g41 : G := {(0,7),(1,7),(2,6),(3,6),(4,5),(5,4),(6,2),(6,3),(7,1),(7,5),(8,8)}
theorem n41 {P : G→Prop} (D : Theory P) : ¬P g41 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g42 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(6,0),(6,5),(7,1),(7,2),(8,5),(8,8)}
theorem n42 {P : G→Prop} (D : Theory P) : ¬P g42 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g43 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,2),(8,4),(8,8)}
theorem n43 {P : G→Prop} (D : Theory P) : ¬P g43 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g44 : G := {(0,6),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,1),(7,2),(8,5),(8,8)}
theorem n44 {P : G→Prop} (D : Theory P) : ¬P g44 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g45 : G := {(0,6),(1,6),(2,5),(3,4),(4,3),(5,2),(6,0),(6,1),(7,7),(8,5),(8,8)}
theorem n45 {P : G→Prop} (D : Theory P) : ¬P g45 :=
  lastNode D _ [0,1,2,3,7,8] [0,1] (by decide) (by decide) (by decide)
def g46 : G := {(1,6),(2,6),(3,4),(4,3),(5,8),(6,1),(6,2),(7,5),(7,7),(8,5),(8,8)}
theorem n46 {P : G→Prop} (D : Theory P) : ¬P g46 :=
  lastNode D _ [0,1,2,3,5,7] [0,1] (by decide) (by decide) (by decide)
def g47 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,6),(8,8)}
theorem n47 {P : G→Prop} (D : Theory P) : ¬P g47 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
