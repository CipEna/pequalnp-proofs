import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g1008 : G := {(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,1),(8,7)}
theorem n1008 {P : G→Prop} (D : Theory P) : ¬P g1008 :=
  lastNode D _ [0,1,2,4,6] [2,4,6] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
