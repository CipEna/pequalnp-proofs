import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.E83
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨2600,468,1560,312,1040,390,624,8580,3120,3744,6240⟩
def right : Weights := ⟨1770,159,930,159,681,306,387,5040,2178,2496,6240⟩
theorem leftRule : Rules left 8 9 2 := by decide
theorem rightRule : Rules right 8 10 3 := by decide
theorem checked : Ticket 8 9 10 2 3 1 2 3 8 10 13 := by
  refine ⟨left,right,6240,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.E83
#print axioms Cached8101.Cross.LinearBudget.E83.checked
