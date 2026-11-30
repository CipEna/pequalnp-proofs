import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V611
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨69,45,54,9,27,0,26,432,84,102,180⟩
def right : Weights := ⟨45,45,54,9,15,0,34,432,60,78,180⟩
theorem leftRule : Rules left 6 9 4 := by decide
theorem rightRule : Rules right 6 9 4 := by decide
theorem checked : Ticket 6 9 9 1 1 2 4 4 0 12 12 := by
  refine ⟨left,right,180,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V611
#print axioms Cached8101.Cross.LinearBudget.V611.checked
