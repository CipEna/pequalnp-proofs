import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g144 : G := {(1,8),(3,4),(4,2),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,1)}
theorem n144 {P : G→Prop} (D : Theory P) : ¬P g144 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g145 : G := {(0,8),(2,1),(3,4),(4,3),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,0)}
theorem n145 {P : G→Prop} (D : Theory P) : ¬P g145 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g146 : G := {(1,8),(2,3),(3,2),(4,5),(4,6),(5,4),(5,6),(6,4),(6,5),(7,7),(8,1)}
theorem n146 {P : G→Prop} (D : Theory P) : ¬P g146 :=
  lastNode D _ [0,1,2,4,7] [0,2,4] true false (by decide) (by decide) (by decide)
def g147 : G := {(2,8),(3,4),(4,3),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,4)}
theorem n147 {P : G→Prop} (D : Theory P) : ¬P g147 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g148 : G := {(3,4),(3,8),(4,3),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,4)}
theorem n148 {P : G→Prop} (D : Theory P) : ¬P g148 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g149 : G := {(2,8),(3,4),(4,3),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,2)}
theorem n149 {P : G→Prop} (D : Theory P) : ¬P g149 :=
  lastNode D _ [0,1,2,3,5] [0,1,3] true false (by decide) (by decide) (by decide)
def g150 : G := {(2,8),(3,4),(4,3),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,1)}
theorem n150 {P : G→Prop} (D : Theory P) : ¬P g150 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g151 : G := {(3,4),(3,8),(4,3),(4,8),(5,6),(5,7),(6,5),(6,7),(7,5),(7,6),(8,2)}
theorem n151 {P : G→Prop} (D : Theory P) : ¬P g151 :=
  lastNode D _ [0,1,2,3,5] [0,1,3] true false (by decide) (by decide) (by decide)
def g152 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0),(5,8),(6,5),(6,7),(7,4),(7,6)}
theorem n152 {P : G→Prop} (D : Theory P) : ¬P g152 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g153 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,8),(7,0),(7,6),(8,5)}
theorem n153 {P : G→Prop} (D : Theory P) : ¬P g153 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g154 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(5,8),(6,4),(6,5),(7,0),(7,4)}
theorem n154 {P : G→Prop} (D : Theory P) : ¬P g154 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g155 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(6,5),(7,0),(7,4)}
theorem n155 {P : G→Prop} (D : Theory P) : ¬P g155 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g156 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(6,5),(7,0),(7,7)}
theorem n156 {P : G→Prop} (D : Theory P) : ¬P g156 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g157 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,0),(5,8),(6,5),(6,7),(7,6),(7,7)}
theorem n157 {P : G→Prop} (D : Theory P) : ¬P g157 :=
  lastNode D _ [0,1,3,6] [0,1,3] false false (by decide) (by decide) (by decide)
def g158 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(6,0),(6,8),(7,5),(7,6),(8,5)}
theorem n158 {P : G→Prop} (D : Theory P) : ¬P g158 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g159 : G := {(0,7),(1,5),(2,3),(3,2),(3,8),(4,6),(5,1),(6,4),(6,5),(7,0),(7,4)}
theorem n159 {P : G→Prop} (D : Theory P) : ¬P g159 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g160 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,1),(6,7),(7,0),(7,5)}
theorem n160 {P : G→Prop} (D : Theory P) : ¬P g160 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g161 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(6,7),(7,0),(7,5)}
theorem n161 {P : G→Prop} (D : Theory P) : ¬P g161 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g162 : G := {(0,4),(1,5),(2,3),(3,2),(3,8),(4,0),(5,1),(6,4),(6,7),(7,5),(7,6)}
theorem n162 {P : G→Prop} (D : Theory P) : ¬P g162 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g163 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,0),(7,6),(8,4)}
theorem n163 {P : G→Prop} (D : Theory P) : ¬P g163 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g164 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(4,8),(5,0),(6,5),(6,7),(7,6),(7,7)}
theorem n164 {P : G→Prop} (D : Theory P) : ¬P g164 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g165 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(4,8),(5,6),(6,5),(6,7),(7,0),(7,5)}
theorem n165 {P : G→Prop} (D : Theory P) : ¬P g165 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g166 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,0),(7,6),(8,5)}
theorem n166 {P : G→Prop} (D : Theory P) : ¬P g166 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g167 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,1),(6,5),(7,0),(7,7)}
theorem n167 {P : G→Prop} (D : Theory P) : ¬P g167 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g168 : G := {(0,6),(1,5),(2,3),(3,2),(4,7),(5,1),(5,8),(6,0),(7,4),(7,6),(8,4)}
theorem n168 {P : G→Prop} (D : Theory P) : ¬P g168 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g169 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(4,8),(5,7),(6,0),(6,5),(7,5),(7,7)}
theorem n169 {P : G→Prop} (D : Theory P) : ¬P g169 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g170 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,8),(7,0),(7,7),(8,5)}
theorem n170 {P : G→Prop} (D : Theory P) : ¬P g170 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g171 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,0),(7,7),(8,6)}
theorem n171 {P : G→Prop} (D : Theory P) : ¬P g171 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g172 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,0),(6,6),(7,1),(7,7)}
theorem n172 {P : G→Prop} (D : Theory P) : ¬P g172 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g173 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(6,0),(6,8),(7,5),(7,7),(8,5)}
theorem n173 {P : G→Prop} (D : Theory P) : ¬P g173 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g174 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(5,7),(5,8),(6,0),(7,5),(7,6),(8,4)}
theorem n174 {P : G→Prop} (D : Theory P) : ¬P g174 :=
  lastNode D _ [0,1,2,5] [0,1,2,5] true false (by decide) (by decide) (by decide)
def g175 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,6),(5,8),(6,5),(7,0),(7,6),(8,4)}
theorem n175 {P : G→Prop} (D : Theory P) : ¬P g175 :=
  lastNode D _ [0,1,2,5] [0,1,2,5] true false (by decide) (by decide) (by decide)
def g176 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,0),(6,7),(6,8),(7,6),(7,8),(8,5)}
theorem n176 {P : G→Prop} (D : Theory P) : ¬P g176 :=
  lastNode D _ [0,1,3,6] [0,1,3,6] true false (by decide) (by decide) (by decide)
def g177 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,0),(7,6),(8,7)}
theorem n177 {P : G→Prop} (D : Theory P) : ¬P g177 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g178 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,0),(6,7),(6,8),(7,6),(7,7),(8,5)}
theorem n178 {P : G→Prop} (D : Theory P) : ¬P g178 :=
  lastNode D _ [0,1,3,6] [0,1,3,6] true false (by decide) (by decide) (by decide)
def g179 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(7,0),(7,6),(8,7)}
theorem n179 {P : G→Prop} (D : Theory P) : ¬P g179 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g180 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,8),(7,1),(7,8),(8,5)}
theorem n180 {P : G→Prop} (D : Theory P) : ¬P g180 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g181 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,0),(7,8),(8,7)}
theorem n181 {P : G→Prop} (D : Theory P) : ¬P g181 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g182 : G := {(0,1),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,7)}
theorem n182 {P : G→Prop} (D : Theory P) : ¬P g182 :=
  lastNode D _ [0,2,4,6] [0,2,4,6] true false (by decide) (by decide) (by decide)
def g183 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,0),(7,8),(8,6),(8,7)}
theorem n183 {P : G→Prop} (D : Theory P) : ¬P g183 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g184 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(5,8),(6,0),(7,5),(7,6),(8,5)}
theorem n184 {P : G→Prop} (D : Theory P) : ¬P g184 :=
  lastNode D _ [0,1,3,7] [0,1,3] false false (by decide) (by decide) (by decide)
def g185 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(7,0),(7,6),(8,5)}
theorem n185 {P : G→Prop} (D : Theory P) : ¬P g185 :=
  lastNode D _ [0,1,3,6] [0,1,3] false false (by decide) (by decide) (by decide)
def g186 : G := {(0,1),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,7),(8,6)}
theorem n186 {P : G→Prop} (D : Theory P) : ¬P g186 :=
  lastNode D _ [0,2,4,7] [0,2,4] false false (by decide) (by decide) (by decide)
def g187 : G := {(0,1),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,8),(8,6),(8,7)}
theorem n187 {P : G→Prop} (D : Theory P) : ¬P g187 :=
  lastNode D _ [0,2,4,6] [0,2,4] false false (by decide) (by decide) (by decide)
def g188 : G := {(0,7),(1,4),(2,6),(3,5),(4,1),(5,3),(5,4),(6,2),(6,3),(7,0),(7,2)}
theorem n188 {P : G→Prop} (D : Theory P) : ¬P g188 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g189 : G := {(0,5),(1,2),(2,1),(3,7),(3,8),(4,6),(5,0),(6,4),(6,5),(7,3),(7,4)}
theorem n189 {P : G→Prop} (D : Theory P) : ¬P g189 :=
  lastNode D _ [0,1,3,4] [0,1,3,4] true false (by decide) (by decide) (by decide)
def g190 : G := {(0,5),(1,2),(2,1),(3,7),(4,6),(5,0),(6,4),(6,5),(7,3),(7,4),(8,3)}
theorem n190 {P : G→Prop} (D : Theory P) : ¬P g190 :=
  lastNode D _ [0,1,3,4] [0,1,4] false false (by decide) (by decide) (by decide)
def g191 : G := {(0,4),(1,2),(2,1),(3,6),(4,0),(5,4),(5,7),(6,3),(6,7),(7,3),(7,5)}
theorem n191 {P : G→Prop} (D : Theory P) : ¬P g191 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
