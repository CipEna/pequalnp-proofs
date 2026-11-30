import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g192 : G := {(0,7),(1,2),(2,1),(3,6),(4,5),(5,4),(5,7),(6,3),(6,4),(7,0),(7,3)}
theorem n192 {P : G→Prop} (D : Theory P) : ¬P g192 :=
  lastNode D _ [0,1,3,4] [0,1,3] false false (by decide) (by decide) (by decide)
def g193 : G := {(0,4),(1,2),(2,1),(3,6),(4,0),(5,3),(5,7),(6,3),(6,4),(7,5),(7,7)}
theorem n193 {P : G→Prop} (D : Theory P) : ¬P g193 :=
  lastNode D _ [0,1,3,5] [0,1,5] false false (by decide) (by decide) (by decide)
def g194 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,6),(5,8),(6,4),(6,5),(7,0),(7,5)}
theorem n194 {P : G→Prop} (D : Theory P) : ¬P g194 :=
  lastNode D _ [0,1,2,5] [0,1,2,5] true false (by decide) (by decide) (by decide)
def g195 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(4,8),(5,1),(6,4),(6,7),(7,0),(7,5)}
theorem n195 {P : G→Prop} (D : Theory P) : ¬P g195 :=
  lastNode D _ [0,1,2,4] [0,1,2,4] true false (by decide) (by decide) (by decide)
def g196 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,7),(7,0),(7,5)}
theorem n196 {P : G→Prop} (D : Theory P) : ¬P g196 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g197 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(4,8),(5,1),(6,4),(6,5),(7,0),(7,7)}
theorem n197 {P : G→Prop} (D : Theory P) : ¬P g197 :=
  lastNode D _ [0,1,2,4] [0,1,2,4] true false (by decide) (by decide) (by decide)
def g198 : G := {(0,7),(1,5),(2,4),(3,6),(3,8),(4,2),(5,1),(6,3),(6,5),(7,0),(7,4)}
theorem n198 {P : G→Prop} (D : Theory P) : ¬P g198 :=
  lastNode D _ [0,1,2,3] [0,1,2,3] true false (by decide) (by decide) (by decide)
def g199 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(5,6),(6,1),(6,4),(7,0),(7,7)}
theorem n199 {P : G→Prop} (D : Theory P) : ¬P g199 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g200 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,4),(5,6),(6,5),(6,6),(7,0),(7,7)}
theorem n200 {P : G→Prop} (D : Theory P) : ¬P g200 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g201 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,6),(6,1),(6,4),(7,0),(7,7)}
theorem n201 {P : G→Prop} (D : Theory P) : ¬P g201 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g202 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,0),(7,7),(8,4)}
theorem n202 {P : G→Prop} (D : Theory P) : ¬P g202 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g203 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,0),(7,7),(8,4)}
theorem n203 {P : G→Prop} (D : Theory P) : ¬P g203 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g204 : G := {(0,7),(1,6),(2,4),(3,5),(4,2),(5,3),(5,4),(6,1),(6,3),(7,0),(7,7)}
theorem n204 {P : G→Prop} (D : Theory P) : ¬P g204 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g205 : G := {(0,7),(1,3),(2,4),(3,1),(4,2),(5,3),(5,6),(6,4),(6,5),(7,0),(7,7)}
theorem n205 {P : G→Prop} (D : Theory P) : ¬P g205 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g206 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,4),(6,0),(6,6),(7,1),(7,7)}
theorem n206 {P : G→Prop} (D : Theory P) : ¬P g206 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g207 : G := {(0,6),(1,5),(2,4),(3,7),(4,2),(5,1),(5,7),(6,0),(6,3),(7,3),(7,4)}
theorem n207 {P : G→Prop} (D : Theory P) : ¬P g207 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g208 : G := {(0,6),(1,5),(2,3),(3,2),(4,7),(4,8),(5,1),(6,0),(6,7),(7,4),(7,5)}
theorem n208 {P : G→Prop} (D : Theory P) : ¬P g208 :=
  lastNode D _ [0,1,2,4] [0,1,2,4] true false (by decide) (by decide) (by decide)
def g209 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(5,6),(6,1),(6,7),(7,0),(7,4)}
theorem n209 {P : G→Prop} (D : Theory P) : ¬P g209 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g210 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(5,4),(5,7),(6,0),(6,7),(7,3),(7,5)}
theorem n210 {P : G→Prop} (D : Theory P) : ¬P g210 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g211 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,7),(7,0),(7,5),(8,4)}
theorem n211 {P : G→Prop} (D : Theory P) : ¬P g211 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g212 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(5,6),(6,4),(6,7),(7,0),(7,4)}
theorem n212 {P : G→Prop} (D : Theory P) : ¬P g212 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g213 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0),(5,6),(6,4),(6,7),(7,6),(7,7)}
theorem n213 {P : G→Prop} (D : Theory P) : ¬P g213 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g214 : G := {(0,6),(1,5),(2,3),(3,2),(4,7),(5,1),(6,0),(6,7),(7,4),(7,5),(8,4)}
theorem n214 {P : G→Prop} (D : Theory P) : ¬P g214 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g215 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,7),(7,0),(7,5),(8,4)}
theorem n215 {P : G→Prop} (D : Theory P) : ¬P g215 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g216 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0),(6,5),(6,7),(7,4),(7,6),(8,7)}
theorem n216 {P : G→Prop} (D : Theory P) : ¬P g216 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g217 : G := {(0,7),(1,5),(2,4),(3,6),(4,2),(5,1),(6,3),(6,5),(7,0),(7,4),(8,3)}
theorem n217 {P : G→Prop} (D : Theory P) : ¬P g217 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g218 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(5,6),(5,7),(6,0),(6,4),(7,5),(7,7)}
theorem n218 {P : G→Prop} (D : Theory P) : ¬P g218 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g219 : G := {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0),(6,5),(6,7),(7,6),(7,7),(8,4)}
theorem n219 {P : G→Prop} (D : Theory P) : ¬P g219 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g220 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(5,4),(5,7),(6,0),(6,3),(7,5),(7,7)}
theorem n220 {P : G→Prop} (D : Theory P) : ¬P g220 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g221 : G := {(0,7),(1,6),(2,4),(3,5),(4,2),(5,3),(5,7),(6,1),(6,4),(7,0),(7,3)}
theorem n221 {P : G→Prop} (D : Theory P) : ¬P g221 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g222 : G := {(0,7),(1,6),(2,4),(3,5),(4,2),(5,3),(5,4),(6,1),(6,7),(7,0),(7,3)}
theorem n222 {P : G→Prop} (D : Theory P) : ¬P g222 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g223 : G := {(0,4),(1,3),(2,7),(3,1),(4,0),(5,4),(5,6),(6,2),(6,5),(7,2),(7,3)}
theorem n223 {P : G→Prop} (D : Theory P) : ¬P g223 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g224 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,6),(5,7),(6,4),(6,5),(7,0),(7,6)}
theorem n224 {P : G→Prop} (D : Theory P) : ¬P g224 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g225 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,6),(6,5),(6,7),(7,0),(7,5),(8,4)}
theorem n225 {P : G→Prop} (D : Theory P) : ¬P g225 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g226 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,0),(7,4),(8,3)}
theorem n226 {P : G→Prop} (D : Theory P) : ¬P g226 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g227 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,0),(7,4),(8,7)}
theorem n227 {P : G→Prop} (D : Theory P) : ¬P g227 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g228 : G := {(0,4),(1,5),(2,3),(3,2),(4,0),(5,1),(6,4),(6,7),(7,5),(7,6),(8,3)}
theorem n228 {P : G→Prop} (D : Theory P) : ¬P g228 :=
  lastNode D _ [0,1,2,6] [0,1,2] false false (by decide) (by decide) (by decide)
def g229 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,0),(7,4),(8,7)}
theorem n229 {P : G→Prop} (D : Theory P) : ¬P g229 :=
  lastNode D _ [0,1,2,4] [0,1,2] false false (by decide) (by decide) (by decide)
def g230 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,4),(5,6),(6,3),(6,5),(7,0),(7,2)}
theorem n230 {P : G→Prop} (D : Theory P) : ¬P g230 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g231 : G := {(0,5),(1,2),(2,1),(3,4),(3,8),(4,3),(5,0),(6,5),(6,7),(7,4),(7,6)}
theorem n231 {P : G→Prop} (D : Theory P) : ¬P g231 :=
  lastNode D _ [0,1,3,6] [0,1,3,6] true false (by decide) (by decide) (by decide)
def g232 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,0),(6,5),(6,7),(7,4),(7,6),(8,3)}
theorem n232 {P : G→Prop} (D : Theory P) : ¬P g232 :=
  lastNode D _ [0,1,3,6] [0,1,6] false false (by decide) (by decide) (by decide)
def g233 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,7),(6,4),(6,5),(7,0),(7,3)}
theorem n233 {P : G→Prop} (D : Theory P) : ¬P g233 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g234 : G := {(0,4),(1,2),(2,1),(3,7),(4,0),(5,4),(5,6),(6,3),(6,5),(7,3),(7,7)}
theorem n234 {P : G→Prop} (D : Theory P) : ¬P g234 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g235 : G := {(0,7),(1,4),(2,3),(3,2),(4,1),(5,6),(5,7),(6,4),(6,5),(7,0),(7,3)}
theorem n235 {P : G→Prop} (D : Theory P) : ¬P g235 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g236 : G := {(0,6),(1,4),(2,3),(3,2),(4,1),(5,7),(6,0),(6,5),(7,5),(7,7),(8,4)}
theorem n236 {P : G→Prop} (D : Theory P) : ¬P g236 :=
  lastNode D _ [0,1,2,5] [0,1,2] false false (by decide) (by decide) (by decide)
def g237 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,6),(7,1),(7,7),(8,5)}
theorem n237 {P : G→Prop} (D : Theory P) : ¬P g237 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g238 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,0),(7,7),(8,6)}
theorem n238 {P : G→Prop} (D : Theory P) : ¬P g238 :=
  lastNode D _ [0,1,2,3] [0,1,2] false false (by decide) (by decide) (by decide)
def g239 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(6,0),(6,5),(7,5),(7,7),(8,6)}
theorem n239 {P : G→Prop} (D : Theory P) : ¬P g239 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
