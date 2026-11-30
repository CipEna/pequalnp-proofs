import PEqualNP.Research.L_meta_8101.L_meta_8101_P8CLayer02
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1478 : G := ∅
def r1478 : List Reason := [.child [2,3,4,5,6,7,8,0,1] g1477,.child [1,3,4,5,6,7,8,0,2] g1477,.child [1,2,4,5,6,7,8,0,3] g1477,.child [1,2,3,5,6,7,8,0,4] g1477,.child [1,2,3,4,6,7,8,0,5] g1477,.child [1,2,3,4,5,7,8,0,6] g1477,.child [0,3,4,5,6,7,8,1,2] g1477,.child [0,2,4,5,6,7,8,1,3] g1477,.child [0,2,3,5,6,7,8,1,4] g1477,.child [0,2,3,4,6,7,8,1,5] g1477,.child [0,2,3,4,5,7,8,1,6] g1477,.child [0,1,4,5,6,7,8,2,3] g1477,.child [0,1,3,5,6,7,8,2,4] g1477,.child [0,1,3,4,6,7,8,2,5] g1477,.child [0,1,3,4,5,7,8,2,6] g1477,.child [0,1,2,5,6,7,8,3,4] g1477,.child [0,1,2,4,6,7,8,3,5] g1477,.child [0,1,2,4,5,7,8,3,6] g1477,.child [0,1,2,3,6,7,8,4,5] g1477,.child [0,1,2,3,5,7,8,4,6] g1477,.child [0,1,2,3,4,7,8,5,6] g1477]
theorem n1478 {P : G→Prop} (D : Theory P) : ¬P g1478 :=
  node D _ [0,1,2,3,4,5,6] [] r1478 (by decide) (by decide) ⟨n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,n1477 D,trivial⟩
end Cached8101.CutNine.Certificate
