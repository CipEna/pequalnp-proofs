import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V812
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨50,30,42,6,20,0,16,294,60,72,120⟩
def right : Weights := ⟨27,6,33,6,9,0,24,153,36,48,120⟩
theorem leftRule : Rules left 8 9 4 := by decide
theorem rightRule : Rules right 8 9 4 := by decide
theorem checked : Ticket 8 9 9 1 2 3 4 4 0 12 12 := by
  refine ⟨left,right,120,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V812
#print axioms Cached8101.Cross.LinearBudget.V812.checked
