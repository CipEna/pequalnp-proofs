import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N10P4Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,150⟩
def right : Weights := ⟨70,14,36,6,25,5,0,228,480,102,150⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 4 2 1 5 5 0 15 15 := by
  refine ⟨left,right,150,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P4Q2
#print axioms Cached8101.Cross.LinearBudget.N10P4Q2.checked

namespace Cached8101.Cross.LinearBudget.N10P4Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,550⟩
def right : Weights := ⟨258,4,230,22,93,93,0,690,1764,374,550⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 4 3 0 5 5 0 15 15 := by
  refine ⟨left,right,550,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P4Q3
#print axioms Cached8101.Cross.LinearBudget.N10P4Q3.checked
