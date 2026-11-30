import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer08
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1249 : G := {(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6)}
def r1249 : List Reason := [.child [0,2,3,4,5,6,7,1,8] g1204,.child [1,0,3,4,5,6,7,2,8] g1200,.child [1,0,5,2,3,6,7,4,8] g1200,.child [1,0,7,2,3,4,5,6,8] g1200,.child [0,3,4,5,6,7,1,2,8] g1201,.child [0,5,2,3,6,7,1,4,8] g1201,.child [0,7,2,3,4,5,1,6,8] g1201,.child [0,1,3,5,6,7,2,4,8] g1196,.child [0,1,3,7,4,5,2,6,8] g1196,.child [0,1,5,7,2,3,4,6,8] g1196,.child [0,1,2,3,4,5,6,7,8] g1245,.child [0,1,2,3,4,5,6,7,8] g1244,.child [0,1,3,4,5,6,7,2,8] g1243,.child [0,1,5,2,3,6,7,4,8] g1243,.child [0,1,7,2,3,4,5,6,8] g1243]
theorem n1249 {P : G→Prop} (D : Theory P) : ¬P g1249 :=
  node D _ [] [0,1,2,4,6] true false r1249 (by decide) (by decide) ⟨n1204 D,n1200 D,n1200 D,n1200 D,n1201 D,n1201 D,n1201 D,n1196 D,n1196 D,n1196 D,n1245 D,n1244 D,n1243 D,n1243 D,n1243 D,trivial⟩
def g1250 : G := {(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8)}
def r1250 : List Reason := [.child [2,0,1,3,4,5,6,7,8] g1204,.child [1,0,4,2,5,6,7,3,8] g1199,.child [1,0,6,2,3,4,7,5,8] g1199,.row 7,.child [0,1,4,2,5,6,7,3,8] g1199,.child [0,1,6,2,3,4,7,5,8] g1199,.row 7,.child [0,1,4,6,2,7,3,5,8] g1198,.row 7,.row 7,.child [1,0,2,3,4,5,6,7,8] g1246,.child [0,1,2,3,4,5,6,7,8] g1246,.child [0,1,2,4,5,6,3,7,8] g1247,.child [0,1,2,6,3,4,5,7,8] g1247,.child [0,1,2,3,4,5,6,7,8] g1248]
theorem n1250 {P : G→Prop} (D : Theory P) : ¬P g1250 :=
  node D _ [] [0,1,3,5,7] true false r1250 (by decide) (by decide) ⟨n1204 D,n1199 D,n1199 D,trivial,n1199 D,n1199 D,trivial,n1198 D,trivial,trivial,n1246 D,n1246 D,n1247 D,n1247 D,n1248 D,trivial⟩
end Cached8101.CutEight.Certificate
