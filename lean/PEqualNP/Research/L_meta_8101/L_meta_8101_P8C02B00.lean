import PEqualNP.Research.L_meta_8101.L_meta_8101_P8CLayer04
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1477 : G := {(7,8),(8,7)}
def r1477 : List Reason := [.child [2,3,4,5,6,0,1,7,8] g1476,.child [1,3,4,5,6,0,2,7,8] g1476,.child [1,2,4,5,6,0,3,7,8] g1476,.child [1,2,3,5,6,0,4,7,8] g1476,.child [1,2,3,4,6,0,5,7,8] g1476,.child [1,2,3,4,5,0,6,7,8] g1476,.child [0,3,4,5,6,1,2,7,8] g1476,.child [0,2,4,5,6,1,3,7,8] g1476,.child [0,2,3,5,6,1,4,7,8] g1476,.child [0,2,3,4,6,1,5,7,8] g1476,.child [0,2,3,4,5,1,6,7,8] g1476,.child [0,1,4,5,6,2,3,7,8] g1476,.child [0,1,3,5,6,2,4,7,8] g1476,.child [0,1,3,4,6,2,5,7,8] g1476,.child [0,1,3,4,5,2,6,7,8] g1476,.child [0,1,2,5,6,3,4,7,8] g1476,.child [0,1,2,4,6,3,5,7,8] g1476,.child [0,1,2,4,5,3,6,7,8] g1476,.child [0,1,2,3,6,4,5,7,8] g1476,.child [0,1,2,3,5,4,6,7,8] g1476,.child [0,1,2,3,4,5,6,7,8] g1476]
theorem n1477 {P : G→Prop} (D : Theory P) : ¬P g1477 :=
  node D _ [0,1,2,3,4,5,6] [] r1477 (by decide) (by decide) ⟨n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,n1476 D,trivial⟩
end Cached8101.CutNine.Certificate
