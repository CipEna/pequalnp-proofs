import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.E82
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨767,177,1062,177,236,0,708,4602,1062,1416,3750⟩
def right : Weights := ⟨1534,150,1050,150,517,192,372,5100,2034,2334,3750⟩
theorem leftRule : Rules left 8 9 2 := by decide
theorem rightRule : Rules right 8 10 3 := by decide
theorem checked : Ticket 8 9 10 2 2 2 2 3 8 12 13 := by
  refine ⟨left,right,3750,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.E82
#print axioms Cached8101.Cross.LinearBudget.E82.checked
