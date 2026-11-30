import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S925
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨50,9,0,6,20,0,0,165,420,72,120⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,120⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 9 5 := by decide
theorem checked : Ticket 9 9 9 2 5 0 5 5 0 15 15 := by
  refine ⟨left,right,120,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S925
#print axioms Cached8101.Cross.LinearBudget.S925.checked
