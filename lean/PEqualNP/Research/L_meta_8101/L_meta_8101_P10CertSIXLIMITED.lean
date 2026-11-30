import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.SIXLIMITED
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨2268,413,882,182,1176,161,343,5754,2268,2548,4004⟩
def right : Weights := ⟨1296,236,504,104,672,92,196,3288,1296,1456,4004⟩
theorem leftRule : Rules left 6 9 4 := by decide
theorem rightRule : Rules right 6 9 4 := by decide
theorem checked : Ticket 6 9 9 2 2 0 4 4 0 4 12 := by
  refine ⟨left,right,4004,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.SIXLIMITED
#print axioms Cached8101.Cross.LinearBudget.SIXLIMITED.checked
