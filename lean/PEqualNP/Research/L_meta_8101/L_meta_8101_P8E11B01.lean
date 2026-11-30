import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g48 : G := {(2,3),(3,2),(4,7),(4,8),(5,6),(5,8),(6,5),(6,7),(7,4),(7,6),(8,5)}
theorem n48 {P : G→Prop} (D : Theory P) : ¬P g48 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g49 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,5)}
theorem n49 {P : G→Prop} (D : Theory P) : ¬P g49 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g50 : G := {(2,7),(3,4),(4,3),(4,8),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,5)}
theorem n50 {P : G→Prop} (D : Theory P) : ¬P g50 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g51 : G := {(2,6),(3,7),(4,5),(4,8),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,1)}
theorem n51 {P : G→Prop} (D : Theory P) : ¬P g51 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g52 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,0)}
theorem n52 {P : G→Prop} (D : Theory P) : ¬P g52 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g53 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,1)}
theorem n53 {P : G→Prop} (D : Theory P) : ¬P g53 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g54 : G := {(2,6),(3,7),(4,5),(4,8),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,5)}
theorem n54 {P : G→Prop} (D : Theory P) : ¬P g54 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g55 : G := {(2,7),(3,5),(4,6),(4,8),(5,3),(5,8),(6,4),(6,7),(7,2),(7,6),(8,5)}
theorem n55 {P : G→Prop} (D : Theory P) : ¬P g55 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g56 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,5)}
theorem n56 {P : G→Prop} (D : Theory P) : ¬P g56 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g57 : G := {(2,5),(3,7),(4,6),(4,8),(5,2),(5,8),(6,4),(6,7),(7,3),(7,6),(8,3)}
theorem n57 {P : G→Prop} (D : Theory P) : ¬P g57 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g58 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,8),(6,4),(6,7),(7,2),(7,6),(8,4)}
theorem n58 {P : G→Prop} (D : Theory P) : ¬P g58 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g59 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(6,7),(7,2),(7,6),(8,3)}
theorem n59 {P : G→Prop} (D : Theory P) : ¬P g59 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g60 : G := {(0,7),(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(6,5),(7,0),(7,1)}
theorem n60 {P : G→Prop} (D : Theory P) : ¬P g60 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g61 : G := {(0,6),(1,6),(2,7),(3,7),(4,5),(5,4),(5,8),(6,0),(6,1),(7,2),(7,3)}
theorem n61 {P : G→Prop} (D : Theory P) : ¬P g61 :=
  lastNode D _ [0,1,2,3,4] [] false true (by decide) (by decide) (by decide)
def g62 : G := {(2,7),(3,7),(3,8),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,2),(7,3)}
theorem n62 {P : G→Prop} (D : Theory P) : ¬P g62 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g63 : G := {(1,8),(2,7),(3,7),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,2),(7,3)}
theorem n63 {P : G→Prop} (D : Theory P) : ¬P g63 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g64 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,5)}
theorem n64 {P : G→Prop} (D : Theory P) : ¬P g64 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g65 : G := {(1,7),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(6,8),(7,1),(7,5),(8,4)}
theorem n65 {P : G→Prop} (D : Theory P) : ¬P g65 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g66 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,4)}
theorem n66 {P : G→Prop} (D : Theory P) : ¬P g66 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g67 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,8),(7,1),(7,2),(8,4)}
theorem n67 {P : G→Prop} (D : Theory P) : ¬P g67 :=
  lastNode D _ [0,1,2,3,4] [] false true (by decide) (by decide) (by decide)
def g68 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,6)}
theorem n68 {P : G→Prop} (D : Theory P) : ¬P g68 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g69 : G := {(1,7),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(6,8),(7,1),(7,5),(8,6)}
theorem n69 {P : G→Prop} (D : Theory P) : ¬P g69 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g70 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,6)}
theorem n70 {P : G→Prop} (D : Theory P) : ¬P g70 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g71 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,8),(7,1),(7,2),(8,6)}
theorem n71 {P : G→Prop} (D : Theory P) : ¬P g71 :=
  lastNode D _ [0,1,2,3,4] [] false true (by decide) (by decide) (by decide)
def g72 : G := {(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(6,8),(7,1),(7,6),(8,6)}
theorem n72 {P : G→Prop} (D : Theory P) : ¬P g72 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g73 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,1),(7,5),(8,5)}
theorem n73 {P : G→Prop} (D : Theory P) : ¬P g73 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g74 : G := {(1,6),(2,3),(3,2),(4,7),(5,7),(5,8),(6,1),(6,8),(7,4),(7,5),(8,4)}
theorem n74 {P : G→Prop} (D : Theory P) : ¬P g74 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g75 : G := {(1,7),(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,1),(7,4),(8,4)}
theorem n75 {P : G→Prop} (D : Theory P) : ¬P g75 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g76 : G := {(1,7),(2,5),(3,6),(4,7),(5,2),(5,8),(6,3),(6,8),(7,1),(7,4),(8,4)}
theorem n76 {P : G→Prop} (D : Theory P) : ¬P g76 :=
  lastNode D _ [0,1,2,3,4] [] false true (by decide) (by decide) (by decide)
def g77 : G := {(1,4),(2,3),(3,2),(4,1),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6)}
theorem n77 {P : G→Prop} (D : Theory P) : ¬P g77 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g78 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,0)}
theorem n78 {P : G→Prop} (D : Theory P) : ¬P g78 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g79 : G := {(1,7),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(6,8),(7,1),(7,5),(8,0)}
theorem n79 {P : G→Prop} (D : Theory P) : ¬P g79 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g80 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,0)}
theorem n80 {P : G→Prop} (D : Theory P) : ¬P g80 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g81 : G := {(1,7),(2,7),(3,5),(4,6),(5,3),(5,8),(6,4),(6,8),(7,1),(7,2),(8,0)}
theorem n81 {P : G→Prop} (D : Theory P) : ¬P g81 :=
  lastNode D _ [0,1,2,3,4] [] false true (by decide) (by decide) (by decide)
def g82 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(7,1),(7,5),(8,5),(8,6)}
theorem n82 {P : G→Prop} (D : Theory P) : ¬P g82 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g83 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,0),(6,2),(7,1),(7,5),(8,5)}
theorem n83 {P : G→Prop} (D : Theory P) : ¬P g83 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g84 : G := {(0,8),(1,7),(2,6),(3,5),(4,7),(5,3),(6,2),(6,5),(7,1),(7,4),(8,4)}
theorem n84 {P : G→Prop} (D : Theory P) : ¬P g84 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g85 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,6),(6,2),(6,5),(7,1),(7,7),(8,5)}
theorem n85 {P : G→Prop} (D : Theory P) : ¬P g85 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g86 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(7,1),(7,6),(8,0),(8,6)}
theorem n86 {P : G→Prop} (D : Theory P) : ¬P g86 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g87 : G := {(0,8),(1,7),(2,7),(3,5),(4,6),(5,3),(6,4),(7,1),(7,2),(8,5),(8,6)}
theorem n87 {P : G→Prop} (D : Theory P) : ¬P g87 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g88 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,1),(7,2),(8,5),(8,6)}
theorem n88 {P : G→Prop} (D : Theory P) : ¬P g88 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g89 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,0),(8,6)}
theorem n89 {P : G→Prop} (D : Theory P) : ¬P g89 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g90 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6)}
theorem n90 {P : G→Prop} (D : Theory P) : ¬P g90 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g91 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,5),(7,1),(7,5),(8,0)}
theorem n91 {P : G→Prop} (D : Theory P) : ¬P g91 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g92 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0)}
theorem n92 {P : G→Prop} (D : Theory P) : ¬P g92 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g93 : G := {(0,6),(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(7,1),(7,6),(8,0)}
theorem n93 {P : G→Prop} (D : Theory P) : ¬P g93 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g94 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,7),(7,6),(7,7),(8,0)}
theorem n94 {P : G→Prop} (D : Theory P) : ¬P g94 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g95 : G := {(0,6),(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,0)}
theorem n95 {P : G→Prop} (D : Theory P) : ¬P g95 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
