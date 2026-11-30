import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.S933
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨76,12,0,9,31,0,0,240,633,108,180⟩
def right : Weights := ⟨48,0,0,9,21,0,0,180,549,72,180⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 9 5 := by decide
theorem checked : Ticket 9 9 9 3 3 1 5 5 0 15 15 := by
  refine ⟨left,right,180,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.S933
#print axioms Cached8101.Cross.LinearBudget.S933.checked
