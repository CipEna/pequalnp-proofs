import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S1022
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨42,12,0,6,12,0,0,216,426,72,150⟩
def right : Weights := ⟨46,14,0,6,13,0,0,228,438,78,150⟩
theorem leftRule : Rules left 10 10 5 := by decide
theorem rightRule : Rules right 10 10 5 := by decide
theorem checked : Ticket 10 10 10 2 2 4 5 5 0 15 15 := by
  refine ⟨left,right,150,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S1022
#print axioms Cached8101.Cross.LinearBudget.S1022.checked
