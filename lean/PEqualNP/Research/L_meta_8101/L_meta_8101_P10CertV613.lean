import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V613
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨336,153,272,51,93,0,144,1836,486,603,1215⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,1215⟩
theorem leftRule : Rules left 6 9 4 := by decide
theorem rightRule : Rules right 6 9 4 := by decide
theorem checked : Ticket 6 9 9 1 3 0 4 4 0 12 12 := by
  refine ⟨left,right,1215,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V613
#print axioms Cached8101.Cross.LinearBudget.V613.checked
