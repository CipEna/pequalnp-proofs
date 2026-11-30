import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N10P3Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,90⟩
def right : Weights := ⟨50,8,42,2,15,15,0,126,240,74,90⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 3 2 2 5 5 0 15 15 := by
  refine ⟨left,right,90,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P3Q2
#print axioms Cached8101.Cross.LinearBudget.N10P3Q2.checked

namespace Cached8101.Cross.LinearBudget.N10P3Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨40,8,0,4,16,0,8,120,48,56,204⟩
def right : Weights := ⟨101,0,106,7,34,46,0,246,618,148,204⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 3 3 1 5 5 0 15 15 := by
  refine ⟨left,right,204,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P3Q3
#print axioms Cached8101.Cross.LinearBudget.N10P3Q3.checked

namespace Cached8101.Cross.LinearBudget.N10P3Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨68,4,0,11,29,0,40,240,78,100,220⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,220⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 3 4 0 5 5 0 15 15 := by
  refine ⟨left,right,220,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P3Q4
#print axioms Cached8101.Cross.LinearBudget.N10P3Q4.checked
