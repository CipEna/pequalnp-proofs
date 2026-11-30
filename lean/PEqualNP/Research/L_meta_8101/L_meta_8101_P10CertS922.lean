import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S922
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨16,4,0,2,6,0,0,60,138,24,42⟩
def right : Weights := ⟨10,4,0,2,3,0,0,60,120,18,42⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 9 5 := by decide
theorem checked : Ticket 9 9 9 2 2 3 5 5 0 15 15 := by
  refine ⟨left,right,42,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S922
#print axioms Cached8101.Cross.LinearBudget.S922.checked
