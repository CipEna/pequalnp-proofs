import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.V833
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨312,0,288,45,123,99,144,1008,378,468,900⟩
def right : Weights := ⟨248,0,192,45,107,51,176,912,282,372,900⟩
theorem leftRule : Rules left 8 9 4 := by decide
theorem rightRule : Rules right 8 9 4 := by decide
theorem checked : Ticket 8 9 9 3 3 0 4 4 0 12 12 := by
  refine ⟨left,right,900,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.V833
#print axioms Cached8101.Cross.LinearBudget.V833.checked
