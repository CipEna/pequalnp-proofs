import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N11P1Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨780,1080,0,180,240,0,720,10080,1080,1440,3660⟩
def right : Weights := ⟨1366,244,915,122,378,0,0,5490,9588,2220,3660⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 1 2 4 5 5 0 15 15 := by
  refine ⟨left,right,3660,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P1Q2
#print axioms Cached8101.Cross.LinearBudget.N11P1Q2.checked

namespace Cached8101.Cross.LinearBudget.N11P1Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨8733,11466,0,1911,2661,0,7418,107016,12144,15966,38970⟩
def right : Weights := ⟨16202,0,8904,1299,5999,3153,0,43788,107061,23004,38970⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 1 3 3 5 5 0 15 15 := by
  refine ⟨left,right,38970,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P1Q3
#print axioms Cached8101.Cross.LinearBudget.N11P1Q3.checked

namespace Cached8101.Cross.LinearBudget.N11P1Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨19,18,0,3,7,0,10,168,24,30,60⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,60⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 1 4 2 5 5 0 15 15 := by
  refine ⟨left,right,60,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P1Q4
#print axioms Cached8101.Cross.LinearBudget.N11P1Q4.checked

namespace Cached8101.Cross.LinearBudget.N11P1Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨59,36,0,9,17,0,26,378,84,102,210⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,210⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 1 5 1 5 5 0 15 15 := by
  refine ⟨left,right,210,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P1Q5
#print axioms Cached8101.Cross.LinearBudget.N11P1Q5.checked

namespace Cached8101.Cross.LinearBudget.N11P1Q6
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨59,25,0,9,17,0,26,312,84,102,210⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,210⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 1 6 0 5 5 0 15 15 := by
  refine ⟨left,right,210,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P1Q6
#print axioms Cached8101.Cross.LinearBudget.N11P1Q6.checked
