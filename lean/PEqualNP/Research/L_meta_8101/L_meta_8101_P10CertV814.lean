import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V814
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨32,10,25,5,11,0,16,150,42,52,105⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,105⟩
theorem leftRule : Rules left 8 9 4 := by decide
theorem rightRule : Rules right 8 9 4 := by decide
theorem checked : Ticket 8 9 9 1 4 1 4 4 0 12 12 := by
  refine ⟨left,right,105,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V814
#print axioms Cached8101.Cross.LinearBudget.V814.checked
