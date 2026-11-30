import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N11P2Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨390,153,0,102,110,0,434,2805,560,816,2100⟩
def right : Weights := ⟨794,140,525,70,222,0,0,3150,5532,1284,2100⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 2 2 3 5 5 0 15 15 := by
  refine ⟨left,right,2100,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P2Q2
#print axioms Cached8101.Cross.LinearBudget.N11P2Q2.checked

namespace Cached8101.Cross.LinearBudget.N11P2Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨17466,6411,0,3822,5322,0,14836,108495,24288,31932,77940⟩
def right : Weights := ⟨32404,0,17808,2598,11998,6306,0,87576,214122,46008,77940⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 2 3 2 5 5 0 15 15 := by
  refine ⟨left,right,77940,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P2Q3
#print axioms Cached8101.Cross.LinearBudget.N11P2Q3.checked

namespace Cached8101.Cross.LinearBudget.N11P2Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨294,72,0,36,111,0,94,1080,366,438,756⟩
def right : Weights := ⟨212,0,159,0,53,106,0,318,636,318,756⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 2 4 1 5 5 0 15 15 := by
  refine ⟨left,right,756,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P2Q4
#print axioms Cached8101.Cross.LinearBudget.N11P2Q4.checked

namespace Cached8101.Cross.LinearBudget.N11P2Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨32,10,0,5,11,0,16,150,42,52,105⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,105⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 2 5 0 5 5 0 15 15 := by
  refine ⟨left,right,105,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P2Q5
#print axioms Cached8101.Cross.LinearBudget.N11P2Q5.checked
