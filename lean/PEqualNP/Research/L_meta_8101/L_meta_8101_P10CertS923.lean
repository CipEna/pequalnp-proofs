import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S923
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨54,12,0,6,21,0,0,180,432,78,126⟩
def right : Weights := ⟨32,0,0,6,14,0,0,120,366,48,126⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 9 5 := by decide
theorem checked : Ticket 9 9 9 2 3 2 5 5 0 15 15 := by
  refine ⟨left,right,126,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S923
#print axioms Cached8101.Cross.LinearBudget.S923.checked
