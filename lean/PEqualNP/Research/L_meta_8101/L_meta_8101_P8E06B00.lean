import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer07
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1251 : G := {(3,7),(4,7),(5,6),(6,5),(7,3),(7,4)}
def r1251 : List Reason := [.child [2,3,4,0,1,5,6,7,8] g1239,.child [1,3,4,0,2,5,6,7,8] g1239,.child [1,2,0,4,5,6,3,7,8] g1237,.child [1,2,0,3,5,6,4,7,8] g1237,.child [1,2,0,6,3,4,5,7,8] g1238,.child [0,3,4,1,2,5,6,7,8] g1239,.child [0,2,1,4,5,6,3,7,8] g1237,.child [0,2,1,3,5,6,4,7,8] g1237,.child [0,2,1,6,3,4,5,7,8] g1238,.child [0,1,2,4,5,6,3,7,8] g1237,.child [0,1,2,3,5,6,4,7,8] g1237,.child [0,1,2,6,3,4,5,7,8] g1238,.child [0,1,2,5,6,3,4,7,8] g1241,.child [0,1,2,4,6,3,7,5,8] g1240,.child [0,1,2,3,6,4,7,5,8] g1240]
theorem n1251 {P : G→Prop} (D : Theory P) : ¬P g1251 :=
  node D _ [0,1,2,3,4,5] [] true true r1251 (by decide) (by decide) ⟨n1239 D,n1239 D,n1237 D,n1237 D,n1238 D,n1239 D,n1237 D,n1237 D,n1238 D,n1237 D,n1237 D,n1238 D,n1241 D,n1240 D,n1240 D,trivial⟩
def g1252 : G := {(2,3),(3,2),(4,5),(5,4),(6,7),(7,6)}
def r1252 : List Reason := [.child [0,1,2,3,4,5,6,7,8] g1242,.child [1,0,3,4,5,6,7,2,8] g1239,.child [1,0,5,2,3,6,7,4,8] g1239,.child [1,0,7,2,3,4,5,6,8] g1239,.child [0,1,3,4,5,6,7,2,8] g1239,.child [0,1,5,2,3,6,7,4,8] g1239,.child [0,1,7,2,3,4,5,6,8] g1239,.child [0,1,3,5,6,7,2,4,8] g1237,.child [0,1,3,7,4,5,2,6,8] g1237,.child [0,1,5,7,2,3,4,6,8] g1237,.child [1,0,2,3,4,5,6,7,8] g1249,.child [0,1,2,3,4,5,6,7,8] g1249,.child [0,1,3,4,5,6,7,2,8] g1250,.child [0,1,5,2,3,6,7,4,8] g1250,.child [0,1,7,2,3,4,5,6,8] g1250]
theorem n1252 {P : G→Prop} (D : Theory P) : ¬P g1252 :=
  node D _ [0,1,2,4,6] [] false true r1252 (by decide) (by decide) ⟨n1242 D,n1239 D,n1239 D,n1239 D,n1239 D,n1239 D,n1239 D,n1237 D,n1237 D,n1237 D,n1249 D,n1249 D,n1250 D,n1250 D,n1250 D,trivial⟩
def g1253 : G := {(4,6),(5,7),(6,4),(6,7),(7,5),(7,6)}
def r1253 : List Reason := [.child [2,3,4,5,0,1,6,7,8] g1237,.child [1,3,4,5,0,2,6,7,8] g1237,.child [1,2,4,5,0,3,6,7,8] g1237,.child [1,2,3,0,4,7,5,6,8] g1240,.row 6,.child [0,3,4,5,1,2,6,7,8] g1237,.child [0,2,4,5,1,3,6,7,8] g1237,.child [0,2,3,1,4,7,5,6,8] g1240,.row 6,.child [0,1,4,5,2,3,6,7,8] g1237,.child [0,1,3,2,4,7,5,6,8] g1240,.row 6,.child [0,1,2,3,4,7,5,6,8] g1240,.row 6,.row 6]
theorem n1253 {P : G→Prop} (D : Theory P) : ¬P g1253 :=
  node D _ [0,1,2,3,5,6] [] true true r1253 (by decide) (by decide) ⟨n1237 D,n1237 D,n1237 D,n1240 D,trivial,n1237 D,n1237 D,n1240 D,trivial,n1237 D,n1240 D,trivial,n1240 D,trivial,trivial,trivial⟩
end Cached8101.CutEight.Certificate
