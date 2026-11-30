import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S1044
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨46,0,0,6,19,0,0,150,438,66,150⟩
def right : Weights := ⟨46,0,0,6,19,0,0,150,438,66,150⟩
theorem leftRule : Rules left 10 10 5 := by decide
theorem rightRule : Rules right 10 10 5 := by decide
theorem checked : Ticket 10 10 10 4 4 0 5 5 0 15 15 := by
  refine ⟨left,right,150,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S1044
#print axioms Cached8101.Cross.LinearBudget.S1044.checked
