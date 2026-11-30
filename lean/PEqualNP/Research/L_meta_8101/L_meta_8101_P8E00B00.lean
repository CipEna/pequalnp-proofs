import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer02
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1256 : G := ∅
def r1256 : List Reason := [.child [2,3,4,5,6,7,0,1,8] g1255,.child [1,3,4,5,6,7,0,2,8] g1255,.child [1,2,4,5,6,7,0,3,8] g1255,.child [1,2,3,5,6,7,0,4,8] g1255,.child [1,2,3,4,6,7,0,5,8] g1255,.child [0,3,4,5,6,7,1,2,8] g1255,.child [0,2,4,5,6,7,1,3,8] g1255,.child [0,2,3,5,6,7,1,4,8] g1255,.child [0,2,3,4,6,7,1,5,8] g1255,.child [0,1,4,5,6,7,2,3,8] g1255,.child [0,1,3,5,6,7,2,4,8] g1255,.child [0,1,3,4,6,7,2,5,8] g1255,.child [0,1,2,5,6,7,3,4,8] g1255,.child [0,1,2,4,6,7,3,5,8] g1255,.child [0,1,2,3,6,7,4,5,8] g1255]
theorem n1256 {P : G→Prop} (D : Theory P) : ¬P g1256 :=
  node D _ [0,1,2,3,4,5] [] true true r1256 (by decide) (by decide) ⟨n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,n1255 D,trivial⟩
end Cached8101.CutEight.Certificate
