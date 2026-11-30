import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g0 : G := {(1,7),(2,7),(3,6),(4,5),(4,8),(5,4),(5,6),(6,3),(6,5),(7,1),(7,2)}
theorem n0 {P : G→Prop} (D : Theory P) : ¬P g0 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g1 : G := {(1,7),(2,5),(3,6),(4,7),(4,8),(5,2),(5,6),(6,3),(6,5),(7,1),(7,4)}
theorem n1 {P : G→Prop} (D : Theory P) : ¬P g1 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g2 : G := {(0,8),(1,7),(2,7),(3,5),(4,6),(5,3),(5,6),(6,4),(6,5),(7,1),(7,2)}
theorem n2 {P : G→Prop} (D : Theory P) : ¬P g2 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g3 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(5,4),(6,4),(6,7),(7,0),(7,6)}
theorem n3 {P : G→Prop} (D : Theory P) : ¬P g3 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g4 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,0),(7,6)}
theorem n4 {P : G→Prop} (D : Theory P) : ¬P g4 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g5 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,6),(5,7),(6,0),(6,5),(7,5),(7,7)}
theorem n5 {P : G→Prop} (D : Theory P) : ¬P g5 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g6 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(6,7),(7,0),(7,6),(8,5)}
theorem n6 {P : G→Prop} (D : Theory P) : ¬P g6 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g7 : G := {(0,7),(1,5),(2,6),(3,4),(4,3),(5,1),(5,6),(6,2),(6,5),(7,0),(7,7)}
theorem n7 {P : G→Prop} (D : Theory P) : ¬P g7 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g8 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,4),(6,0),(6,7),(7,1),(7,6)}
theorem n8 {P : G→Prop} (D : Theory P) : ¬P g8 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g9 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,0),(6,7),(7,1),(7,6)}
theorem n9 {P : G→Prop} (D : Theory P) : ¬P g9 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g10 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,4),(5,6),(6,5),(6,7),(7,0),(7,6)}
theorem n10 {P : G→Prop} (D : Theory P) : ¬P g10 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g11 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,7),(7,1),(7,6),(8,5)}
theorem n11 {P : G→Prop} (D : Theory P) : ¬P g11 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g12 : G := {(1,8),(2,6),(3,7),(4,5),(4,6),(5,4),(5,7),(6,2),(6,4),(7,3),(7,5)}
theorem n12 {P : G→Prop} (D : Theory P) : ¬P g12 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g13 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,6),(8,4),(8,5)}
theorem n13 {P : G→Prop} (D : Theory P) : ¬P g13 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g14 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,4),(8,5)}
theorem n14 {P : G→Prop} (D : Theory P) : ¬P g14 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g15 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,1),(8,5)}
theorem n15 {P : G→Prop} (D : Theory P) : ¬P g15 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g16 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,0),(8,5)}
theorem n16 {P : G→Prop} (D : Theory P) : ¬P g16 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g17 : G := {(0,8),(2,7),(3,4),(4,3),(5,1),(5,6),(6,5),(6,7),(7,2),(7,6),(8,0)}
theorem n17 {P : G→Prop} (D : Theory P) : ¬P g17 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g18 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,4),(6,4),(6,7),(7,2),(7,6),(8,1)}
theorem n18 {P : G→Prop} (D : Theory P) : ¬P g18 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g19 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,0)}
theorem n19 {P : G→Prop} (D : Theory P) : ¬P g19 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g20 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,1),(8,5)}
theorem n20 {P : G→Prop} (D : Theory P) : ¬P g20 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g21 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,0),(8,1)}
theorem n21 {P : G→Prop} (D : Theory P) : ¬P g21 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g22 : G := {(0,8),(2,6),(3,7),(4,5),(5,1),(5,4),(6,2),(6,7),(7,3),(7,6),(8,0)}
theorem n22 {P : G→Prop} (D : Theory P) : ¬P g22 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g23 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,1)}
theorem n23 {P : G→Prop} (D : Theory P) : ¬P g23 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g24 : G := {(0,8),(1,5),(2,6),(3,4),(4,3),(5,1),(5,6),(6,2),(6,5),(7,7),(8,0)}
theorem n24 {P : G→Prop} (D : Theory P) : ¬P g24 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g25 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,5),(7,5),(7,7),(8,1)}
theorem n25 {P : G→Prop} (D : Theory P) : ¬P g25 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g26 : G := {(1,0),(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,1)}
theorem n26 {P : G→Prop} (D : Theory P) : ¬P g26 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g27 : G := {(0,8),(1,6),(2,7),(3,4),(4,3),(5,6),(5,7),(6,1),(6,5),(7,2),(7,5)}
theorem n27 {P : G→Prop} (D : Theory P) : ¬P g27 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g28 : G := {(1,7),(2,3),(3,2),(4,6),(4,8),(5,6),(5,7),(6,4),(6,5),(7,1),(7,5)}
theorem n28 {P : G→Prop} (D : Theory P) : ¬P g28 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g29 : G := {(1,8),(2,3),(3,2),(4,6),(5,7),(6,4),(6,7),(7,5),(7,6),(8,4),(8,5)}
theorem n29 {P : G→Prop} (D : Theory P) : ¬P g29 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g30 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,0),(8,5)}
theorem n30 {P : G→Prop} (D : Theory P) : ¬P g30 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g31 : G := {(1,8),(2,6),(3,7),(4,5),(5,1),(5,4),(6,2),(6,7),(7,3),(7,6),(8,0)}
theorem n31 {P : G→Prop} (D : Theory P) : ¬P g31 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g32 : G := {(0,8),(1,0),(2,6),(3,7),(4,5),(5,4),(6,2),(6,7),(7,3),(7,6),(8,1)}
theorem n32 {P : G→Prop} (D : Theory P) : ¬P g32 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g33 : G := {(1,5),(2,6),(3,4),(4,3),(5,1),(5,6),(6,2),(6,5),(7,7),(7,8),(8,0)}
theorem n33 {P : G→Prop} (D : Theory P) : ¬P g33 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g34 : G := {(0,8),(1,5),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,1)}
theorem n34 {P : G→Prop} (D : Theory P) : ¬P g34 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g35 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,4),(6,4),(6,7),(7,2),(7,6),(8,0)}
theorem n35 {P : G→Prop} (D : Theory P) : ¬P g35 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g36 : G := {(1,8),(2,7),(3,4),(4,3),(5,1),(5,6),(6,5),(6,7),(7,2),(7,6),(8,0)}
theorem n36 {P : G→Prop} (D : Theory P) : ¬P g36 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g37 : G := {(1,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,6),(8,0)}
theorem n37 {P : G→Prop} (D : Theory P) : ¬P g37 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g38 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(5,7),(6,2),(6,5),(7,5),(7,7),(8,0)}
theorem n38 {P : G→Prop} (D : Theory P) : ¬P g38 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g39 : G := {(2,7),(3,6),(3,8),(4,5),(4,7),(5,4),(5,6),(6,3),(6,5),(7,2),(7,4)}
theorem n39 {P : G→Prop} (D : Theory P) : ¬P g39 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g40 : G := {(1,6),(2,7),(3,4),(4,3),(4,8),(5,6),(5,7),(6,1),(6,5),(7,2),(7,5)}
theorem n40 {P : G→Prop} (D : Theory P) : ¬P g40 :=
  lastNode D _ [0,1,2,3,5] [] false true (by decide) (by decide) (by decide)
def g41 : G := {(2,3),(3,2),(4,6),(4,8),(5,7),(5,8),(6,4),(6,7),(7,5),(7,6),(8,1)}
theorem n41 {P : G→Prop} (D : Theory P) : ¬P g41 :=
  lastNode D _ [0,1,2,4,5] [0,2,4] true false (by decide) (by decide) (by decide)
def g42 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,0)}
theorem n42 {P : G→Prop} (D : Theory P) : ¬P g42 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g43 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,1)}
theorem n43 {P : G→Prop} (D : Theory P) : ¬P g43 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g44 : G := {(2,7),(3,5),(4,6),(4,8),(5,3),(5,8),(6,4),(6,7),(7,2),(7,6),(8,1)}
theorem n44 {P : G→Prop} (D : Theory P) : ¬P g44 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g45 : G := {(2,3),(3,2),(4,6),(4,8),(5,7),(5,8),(6,4),(6,7),(7,5),(7,6),(8,3)}
theorem n45 {P : G→Prop} (D : Theory P) : ¬P g45 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g46 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,4)}
theorem n46 {P : G→Prop} (D : Theory P) : ¬P g46 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g47 : G := {(2,7),(3,5),(4,6),(4,8),(5,3),(5,8),(6,4),(6,7),(7,2),(7,6),(8,3)}
theorem n47 {P : G→Prop} (D : Theory P) : ¬P g47 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
