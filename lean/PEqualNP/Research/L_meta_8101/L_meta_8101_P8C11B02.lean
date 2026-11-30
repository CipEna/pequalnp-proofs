import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g96 : G := {(2,8),(3,8),(4,7),(5,1),(5,6),(6,5),(6,7),(7,4),(7,6),(8,0),(8,3)}
theorem n96 {P : G→Prop} (D : Theory P) : ¬P g96 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g97 : G := {(1,7),(2,7),(3,5),(4,6),(5,3),(5,6),(6,4),(6,5),(7,0),(7,2),(8,8)}
theorem n97 {P : G→Prop} (D : Theory P) : ¬P g97 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g98 : G := {(1,4),(2,8),(3,6),(4,5),(5,7),(6,0),(6,3),(7,5),(7,8),(8,2),(8,7)}
theorem n98 {P : G→Prop} (D : Theory P) : ¬P g98 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g99 : G := {(1,8),(2,6),(3,7),(4,5),(5,0),(5,4),(6,2),(6,7),(7,3),(7,6),(8,8)}
theorem n99 {P : G→Prop} (D : Theory P) : ¬P g99 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g100 : G := {(1,5),(2,8),(3,6),(4,7),(5,8),(6,3),(6,7),(7,4),(7,6),(8,0),(8,2)}
theorem n100 {P : G→Prop} (D : Theory P) : ¬P g100 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g101 : G := {(2,7),(3,6),(4,5),(4,7),(5,4),(5,6),(6,3),(6,5),(7,1),(7,2),(8,8)}
theorem n101 {P : G→Prop} (D : Theory P) : ¬P g101 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g102 : G := {(2,7),(3,5),(4,6),(5,3),(5,6),(6,4),(6,5),(7,1),(7,2),(8,7),(8,8)}
theorem n102 {P : G→Prop} (D : Theory P) : ¬P g102 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g103 : G := {(2,6),(3,7),(4,5),(4,6),(5,4),(5,7),(6,2),(6,4),(7,3),(7,5),(8,8)}
theorem n103 {P : G→Prop} (D : Theory P) : ¬P g103 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g104 : G := {(1,6),(2,3),(3,2),(4,0),(4,5),(5,4),(5,6),(6,1),(6,5),(7,7),(8,8)}
theorem n104 {P : G→Prop} (D : Theory P) : ¬P g104 :=
  lastNode D _ [0,1,2,4,7,8] [1,2] (by decide) (by decide) (by decide)
def g105 : G := {(1,5),(2,6),(3,4),(4,0),(4,3),(5,1),(5,6),(6,2),(6,5),(7,7),(8,8)}
theorem n105 {P : G→Prop} (D : Theory P) : ¬P g105 :=
  lastNode D _ [0,1,2,3,7,8] [0,1] (by decide) (by decide) (by decide)
def g106 : G := {(0,4),(1,5),(2,3),(3,2),(4,0),(4,5),(5,1),(5,4),(6,6),(7,7),(8,8)}
theorem n106 {P : G→Prop} (D : Theory P) : ¬P g106 :=
  lastNode D _ [0,1,2,6,7,8] [0,1] (by decide) (by decide) (by decide)
def g107 : G := {(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,7),(7,3),(7,6),(8,5),(8,8)}
theorem n107 {P : G→Prop} (D : Theory P) : ¬P g107 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g108 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,2),(7,6),(8,5),(8,8)}
theorem n108 {P : G→Prop} (D : Theory P) : ¬P g108 :=
  lastNode D _ [0,1,2,3,6,8] [0,1] (by decide) (by decide) (by decide)
def g109 : G := {(2,1),(3,8),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,3),(8,4)}
theorem n109 {P : G→Prop} (D : Theory P) : ¬P g109 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g110 : G := {(2,7),(3,7),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,2),(7,3),(8,8)}
theorem n110 {P : G→Prop} (D : Theory P) : ¬P g110 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g111 : G := {(2,4),(3,8),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,3),(8,4)}
theorem n111 {P : G→Prop} (D : Theory P) : ¬P g111 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g112 : G := {(2,5),(3,4),(4,3),(5,1),(5,2),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n112 {P : G→Prop} (D : Theory P) : ¬P g112 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] (by decide) (by decide) (by decide)
def g113 : G := {(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n113 {P : G→Prop} (D : Theory P) : ¬P g113 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] (by decide) (by decide) (by decide)
def g114 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,8)}
theorem n114 {P : G→Prop} (D : Theory P) : ¬P g114 :=
  lastNode D _ [0,1,3,5,8] [0,1,3] (by decide) (by decide) (by decide)
def g115 : G := {(2,1),(3,5),(4,0),(5,3),(5,4),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n115 {P : G→Prop} (D : Theory P) : ¬P g115 :=
  lastNode D _ [0,1,2,3,4,6] [2,3] (by decide) (by decide) (by decide)
def g116 : G := {(2,4),(3,1),(4,2),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,8)}
theorem n116 {P : G→Prop} (D : Theory P) : ¬P g116 :=
  lastNode D _ [0,1,2,3,5,8] [0,2] (by decide) (by decide) (by decide)
def g117 : G := {(2,1),(3,5),(4,1),(5,3),(5,4),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n117 {P : G→Prop} (D : Theory P) : ¬P g117 :=
  lastNode D _ [0,1,2,3,4,6] [0,2] (by decide) (by decide) (by decide)
def g118 : G := {(2,8),(3,8),(4,1),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,3),(8,4)}
theorem n118 {P : G→Prop} (D : Theory P) : ¬P g118 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g119 : G := {(2,5),(3,4),(4,1),(5,2),(5,3),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n119 {P : G→Prop} (D : Theory P) : ¬P g119 :=
  lastNode D _ [0,1,2,3,4,6] [0,2] (by decide) (by decide) (by decide)
def g120 : G := {(2,3),(3,2),(4,1),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,4),(8,8)}
theorem n120 {P : G→Prop} (D : Theory P) : ¬P g120 :=
  lastNode D _ [0,1,2,4,5,8] [0,2] (by decide) (by decide) (by decide)
def g121 : G := {(1,5),(2,5),(3,4),(4,3),(5,2),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n121 {P : G→Prop} (D : Theory P) : ¬P g121 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] (by decide) (by decide) (by decide)
def g122 : G := {(1,2),(2,1),(3,4),(4,5),(5,3),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n122 {P : G→Prop} (D : Theory P) : ¬P g122 :=
  lastNode D _ [0,1,3,4,5,6] [0,1] (by decide) (by decide) (by decide)
def g123 : G := {(1,4),(2,3),(3,2),(4,5),(5,0),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n123 {P : G→Prop} (D : Theory P) : ¬P g123 :=
  lastNode D _ [0,1,2,4,5,6] [1,2] (by decide) (by decide) (by decide)
def g124 : G := {(3,4),(4,2),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,1),(8,8)}
theorem n124 {P : G→Prop} (D : Theory P) : ¬P g124 :=
  lastNode D _ [0,1,2,3,5,8] [0,2] (by decide) (by decide) (by decide)
def g125 : G := {(2,3),(3,2),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,7),(8,1),(8,8)}
theorem n125 {P : G→Prop} (D : Theory P) : ¬P g125 :=
  lastNode D _ [0,1,2,4,7,8] [0,2] (by decide) (by decide) (by decide)
def g126 : G := {(2,8),(3,4),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,2),(8,8)}
theorem n126 {P : G→Prop} (D : Theory P) : ¬P g126 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] (by decide) (by decide) (by decide)
def g127 : G := {(2,1),(3,4),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,0),(8,8)}
theorem n127 {P : G→Prop} (D : Theory P) : ¬P g127 :=
  lastNode D _ [0,1,2,3,5,8] [2,3] (by decide) (by decide) (by decide)
def g128 : G := {(2,4),(3,5),(4,1),(5,0),(5,3),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n128 {P : G→Prop} (D : Theory P) : ¬P g128 :=
  lastNode D _ [0,1,2,3,4,6] [0,2] (by decide) (by decide) (by decide)
def g129 : G := {(2,8),(3,4),(4,1),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,8)}
theorem n129 {P : G→Prop} (D : Theory P) : ¬P g129 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g130 : G := {(2,4),(3,8),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,1),(8,3)}
theorem n130 {P : G→Prop} (D : Theory P) : ¬P g130 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g131 : G := {(2,7),(3,7),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,1),(7,3),(8,8)}
theorem n131 {P : G→Prop} (D : Theory P) : ¬P g131 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g132 : G := {(2,8),(3,1),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,0),(8,4)}
theorem n132 {P : G→Prop} (D : Theory P) : ¬P g132 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g133 : G := {(3,7),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,2),(7,3),(8,7),(8,8)}
theorem n133 {P : G→Prop} (D : Theory P) : ¬P g133 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g134 : G := {(1,4),(2,3),(3,2),(4,0),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,8)}
theorem n134 {P : G→Prop} (D : Theory P) : ¬P g134 :=
  lastNode D _ [0,1,2,4,5,8] [1,2] (by decide) (by decide) (by decide)
def g135 : G := {(2,3),(3,1),(3,2),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,7),(8,8)}
theorem n135 {P : G→Prop} (D : Theory P) : ¬P g135 :=
  lastNode D _ [0,1,2,4,7,8] [0,1] (by decide) (by decide) (by decide)
def g136 : G := {(1,2),(2,1),(3,4),(3,5),(4,3),(4,5),(5,3),(5,4),(6,6),(7,7),(8,8)}
theorem n136 {P : G→Prop} (D : Theory P) : ¬P g136 :=
  lastNode D _ [0,1,3,6,7,8] [0,1] (by decide) (by decide) (by decide)
def g137 : G := {(1,0),(2,3),(3,2),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,7),(8,8)}
theorem n137 {P : G→Prop} (D : Theory P) : ¬P g137 :=
  lastNode D _ [0,1,2,4,7,8] [1,2] (by decide) (by decide) (by decide)
def g138 : G := {(3,7),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,3),(7,8),(8,7),(8,8)}
theorem n138 {P : G→Prop} (D : Theory P) : ¬P g138 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g139 : G := {(1,8),(2,8),(3,7),(4,6),(5,0),(6,2),(6,4),(7,0),(7,3),(8,1),(8,5)}
theorem n139 {P : G→Prop} (D : Theory P) : ¬P g139 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g140 : G := {(0,8),(1,7),(2,8),(3,6),(4,5),(5,4),(6,2),(7,1),(7,6),(8,0),(8,3)}
theorem n140 {P : G→Prop} (D : Theory P) : ¬P g140 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g141 : G := {(1,8),(2,8),(3,6),(4,0),(5,7),(6,3),(6,5),(7,0),(7,5),(8,2),(8,4)}
theorem n141 {P : G→Prop} (D : Theory P) : ¬P g141 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g142 : G := {(0,8),(1,8),(2,6),(3,4),(4,3),(5,7),(6,5),(7,5),(7,6),(8,1),(8,2)}
theorem n142 {P : G→Prop} (D : Theory P) : ¬P g142 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g143 : G := {(1,8),(2,8),(3,4),(4,3),(5,0),(6,2),(6,7),(7,0),(7,6),(8,1),(8,5)}
theorem n143 {P : G→Prop} (D : Theory P) : ¬P g143 :=
  lastNode D _ [0,1,2,3,5,6] [1,3] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
