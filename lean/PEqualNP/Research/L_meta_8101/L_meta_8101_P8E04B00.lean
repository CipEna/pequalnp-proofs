import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer06
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1254 : G := {(4,5),(5,4),(6,7),(7,6)}
def r1254 : List Reason := [.child [2,3,0,1,4,5,6,7,8] g1252,.child [1,3,0,2,4,5,6,7,8] g1252,.child [1,2,0,3,4,5,6,7,8] g1252,.child [1,2,3,0,5,6,7,4,8] g1251,.child [1,2,3,0,7,4,5,6,8] g1251,.child [0,3,1,2,4,5,6,7,8] g1252,.child [0,2,1,3,4,5,6,7,8] g1252,.child [0,2,3,1,5,6,7,4,8] g1251,.child [0,2,3,1,7,4,5,6,8] g1251,.child [0,1,2,3,4,5,6,7,8] g1252,.child [0,1,3,2,5,6,7,4,8] g1251,.child [0,1,3,2,7,4,5,6,8] g1251,.child [0,1,2,3,5,6,7,4,8] g1251,.child [0,1,2,3,7,4,5,6,8] g1251,.child [0,1,2,3,5,7,4,6,8] g1253]
theorem n1254 {P : G→Prop} (D : Theory P) : ¬P g1254 :=
  node D _ [0,1,2,3,4,6] [] true true r1254 (by decide) (by decide) ⟨n1252 D,n1252 D,n1252 D,n1251 D,n1251 D,n1252 D,n1252 D,n1251 D,n1251 D,n1252 D,n1251 D,n1251 D,n1251 D,n1251 D,n1253 D,trivial⟩
end Cached8101.CutEight.Certificate
