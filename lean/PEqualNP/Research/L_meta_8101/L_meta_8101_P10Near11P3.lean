import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N11P3Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,120⟩
def right : Weights := ⟨60,8,30,4,20,5,0,180,360,88,120⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 3 2 2 5 5 0 15 15 := by
  refine ⟨left,right,120,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P3Q2
#print axioms Cached8101.Cross.LinearBudget.N11P3Q2.checked

namespace Cached8101.Cross.LinearBudget.N11P3Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,52⟩
def right : Weights := ⟨30,0,20,1,9,9,0,60,135,44,52⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 3 3 1 5 5 0 15 15 := by
  refine ⟨left,right,52,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P3Q3
#print axioms Cached8101.Cross.LinearBudget.N11P3Q3.checked

namespace Cached8101.Cross.LinearBudget.N11P3Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,52⟩
def right : Weights := ⟨30,0,20,1,9,9,0,60,135,44,52⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 11 5 := by decide
theorem checked : Ticket 9 9 11 3 4 0 5 5 0 15 15 := by
  refine ⟨left,right,52,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N11P3Q4
#print axioms Cached8101.Cross.LinearBudget.N11P3Q4.checked
