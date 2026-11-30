import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N10P1Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨1725,2250,0,375,525,0,1450,21000,2400,3150,7650⟩
def right : Weights := ⟨2868,666,1980,306,924,0,0,11484,22374,4500,7650⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 1 2 4 5 5 0 15 15 := by
  refine ⟨left,right,7650,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P1Q2
#print axioms Cached8101.Cross.LinearBudget.N10P1Q2.checked

namespace Cached8101.Cross.LinearBudget.N10P1Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨83,90,0,15,29,0,54,840,108,138,300⟩
def right : Weights := ⟨112,0,90,12,43,33,0,330,876,162,300⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 1 3 3 5 5 0 15 15 := by
  refine ⟨left,right,300,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P1Q3
#print axioms Cached8101.Cross.LinearBudget.N10P1Q3.checked

namespace Cached8101.Cross.LinearBudget.N10P1Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨19,12,0,3,7,0,10,126,24,30,60⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,60⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 1 4 2 5 5 0 15 15 := by
  refine ⟨left,right,60,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P1Q4
#print axioms Cached8101.Cross.LinearBudget.N10P1Q4.checked

namespace Cached8101.Cross.LinearBudget.N10P1Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨125,55,0,19,35,0,54,672,180,222,450⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,450⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 1 5 1 5 5 0 15 15 := by
  refine ⟨left,right,450,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P1Q5
#print axioms Cached8101.Cross.LinearBudget.N10P1Q5.checked

namespace Cached8101.Cross.LinearBudget.N10P1Q6
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨59,25,0,9,17,0,26,312,84,102,210⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,210⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 1 6 0 5 5 0 15 15 := by
  refine ⟨left,right,210,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P1Q6
#print axioms Cached8101.Cross.LinearBudget.N10P1Q6.checked
