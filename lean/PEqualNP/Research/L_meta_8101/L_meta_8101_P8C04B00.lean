import PEqualNP.Research.L_meta_8101.L_meta_8101_P8CLayer06
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1476 : G := {(5,6),(6,5),(7,8),(8,7)}
def r1476 : List Reason := [.child [2,3,4,0,1,5,6,7,8] g1474,.child [1,3,4,0,2,5,6,7,8] g1474,.child [1,2,4,0,3,5,6,7,8] g1474,.child [1,2,3,0,4,5,6,7,8] g1474,.child [1,2,3,4,0,6,7,8,5] g1473,.child [1,2,3,4,0,8,5,6,7] g1473,.child [0,3,4,1,2,5,6,7,8] g1474,.child [0,2,4,1,3,5,6,7,8] g1474,.child [0,2,3,1,4,5,6,7,8] g1474,.child [0,2,3,4,1,6,7,8,5] g1473,.child [0,2,3,4,1,8,5,6,7] g1473,.child [0,1,4,2,3,5,6,7,8] g1474,.child [0,1,3,2,4,5,6,7,8] g1474,.child [0,1,3,4,2,6,7,8,5] g1473,.child [0,1,3,4,2,8,5,6,7] g1473,.child [0,1,2,3,4,5,6,7,8] g1474,.child [0,1,2,4,3,6,7,8,5] g1473,.child [0,1,2,4,3,8,5,6,7] g1473,.child [0,1,2,3,4,6,7,8,5] g1473,.child [0,1,2,3,4,8,5,6,7] g1473,.child [0,1,2,3,4,6,8,5,7] g1475]
theorem n1476 {P : G→Prop} (D : Theory P) : ¬P g1476 :=
  node D _ [0,1,2,3,4,5,7] [] r1476 (by decide) (by decide) ⟨n1474 D,n1474 D,n1474 D,n1474 D,n1473 D,n1473 D,n1474 D,n1474 D,n1474 D,n1473 D,n1473 D,n1474 D,n1474 D,n1473 D,n1473 D,n1474 D,n1473 D,n1473 D,n1473 D,n1473 D,n1475 D,trivial⟩
end Cached8101.CutNine.Certificate
