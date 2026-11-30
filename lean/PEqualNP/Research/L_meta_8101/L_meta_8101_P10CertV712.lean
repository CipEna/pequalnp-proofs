import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V712
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨138,108,126,18,54,0,52,1008,168,204,360⟩
def right : Weights := ⟨90,0,99,18,30,15,68,414,120,156,360⟩
theorem leftRule : Rules left 7 9 4 := by decide
theorem rightRule : Rules right 7 9 4 := by decide
theorem checked : Ticket 7 9 9 1 2 2 4 4 0 12 12 := by
  refine ⟨left,right,360,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V712
#print axioms Cached8101.Cross.LinearBudget.V712.checked
