import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer04
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1255 : G := {(6,7),(7,6)}
def r1255 : List Reason := [.child [2,3,4,5,0,1,6,7,8] g1254,.child [1,3,4,5,0,2,6,7,8] g1254,.child [1,2,4,5,0,3,6,7,8] g1254,.child [1,2,3,5,0,4,6,7,8] g1254,.child [1,2,3,4,0,5,6,7,8] g1254,.child [0,3,4,5,1,2,6,7,8] g1254,.child [0,2,4,5,1,3,6,7,8] g1254,.child [0,2,3,5,1,4,6,7,8] g1254,.child [0,2,3,4,1,5,6,7,8] g1254,.child [0,1,4,5,2,3,6,7,8] g1254,.child [0,1,3,5,2,4,6,7,8] g1254,.child [0,1,3,4,2,5,6,7,8] g1254,.child [0,1,2,5,3,4,6,7,8] g1254,.child [0,1,2,4,3,5,6,7,8] g1254,.child [0,1,2,3,4,5,6,7,8] g1254]
theorem n1255 {P : G→Prop} (D : Theory P) : ¬P g1255 :=
  node D _ [0,1,2,3,4,5] [] true true r1255 (by decide) (by decide) ⟨n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,n1254 D,trivial⟩
end Cached8101.CutEight.Certificate
