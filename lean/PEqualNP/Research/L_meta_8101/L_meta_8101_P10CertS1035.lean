import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S1035
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨49,7,0,4,19,0,0,138,347,68,100⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,100⟩
theorem leftRule : Rules left 10 10 5 := by decide
theorem rightRule : Rules right 10 10 5 := by decide
theorem checked : Ticket 10 10 10 3 5 0 5 5 0 15 15 := by
  refine ⟨left,right,100,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S1035
#print axioms Cached8101.Cross.LinearBudget.S1035.checked
