import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V714
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨118,50,97,18,34,0,52,624,168,204,420⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,420⟩
theorem leftRule : Rules left 7 9 4 := by decide
theorem rightRule : Rules right 7 9 4 := by decide
theorem checked : Ticket 7 9 9 1 4 0 4 4 0 12 12 := by
  refine ⟨left,right,420,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V714
#print axioms Cached8101.Cross.LinearBudget.V714.checked
