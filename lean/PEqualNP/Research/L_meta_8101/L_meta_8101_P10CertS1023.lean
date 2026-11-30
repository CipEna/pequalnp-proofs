import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S1023
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨770,154,0,66,275,0,0,2508,5610,1122,1650⟩
def right : Weights := ⟨368,0,0,48,152,0,0,1200,3504,528,1650⟩
theorem leftRule : Rules left 10 10 5 := by decide
theorem rightRule : Rules right 10 10 5 := by decide
theorem checked : Ticket 10 10 10 2 3 3 5 5 0 15 15 := by
  refine ⟨left,right,1650,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S1023
#print axioms Cached8101.Cross.LinearBudget.S1023.checked
