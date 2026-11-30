import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V713
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨19,12,18,3,7,0,10,126,24,30,60⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,60⟩
theorem leftRule : Rules left 7 9 4 := by decide
theorem rightRule : Rules right 7 9 4 := by decide
theorem checked : Ticket 7 9 9 1 3 1 4 4 0 12 12 := by
  refine ⟨left,right,60,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V713
#print axioms Cached8101.Cross.LinearBudget.V713.checked
