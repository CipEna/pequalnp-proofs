import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N10P5Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,75⟩
def right : Weights := ⟨26,6,21,3,8,0,0,111,213,42,75⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 5 2 0 5 5 0 15 15 := by
  refine ⟨left,right,75,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P5Q2
#print axioms Cached8101.Cross.LinearBudget.N10P5Q2.checked
