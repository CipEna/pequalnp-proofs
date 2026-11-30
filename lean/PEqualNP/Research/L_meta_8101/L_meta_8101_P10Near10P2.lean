import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget.N10P2Q2
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨3450,1275,0,750,1050,0,2900,21375,4800,6300,15300⟩
def right : Weights := ⟨5736,1332,3960,612,1848,0,0,22968,44748,9000,15300⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 2 2 3 5 5 0 15 15 := by
  refine ⟨left,right,15300,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P2Q2
#print axioms Cached8101.Cross.LinearBudget.N10P2Q2.checked

namespace Cached8101.Cross.LinearBudget.N10P2Q3
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨5868,2100,0,1050,1884,0,3644,31500,7968,10068,22050⟩
def right : Weights := ⟨8282,0,6690,882,3173,2463,0,24330,64536,11982,22050⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 2 3 2 5 5 0 15 15 := by
  refine ⟨left,right,22050,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P2Q3
#print axioms Cached8101.Cross.LinearBudget.N10P2Q3.checked

namespace Cached8101.Cross.LinearBudget.N10P2Q4
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨54,12,0,6,21,0,14,180,66,78,126⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,126⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 2 4 1 5 5 0 15 15 := by
  refine ⟨left,right,126,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P2Q4
#print axioms Cached8101.Cross.LinearBudget.N10P2Q4.checked

namespace Cached8101.Cross.LinearBudget.N10P2Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
def left : Weights := ⟨32,10,0,5,11,0,16,150,42,52,105⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,105⟩
theorem leftRule : Rules left 9 9 5 := by decide
theorem rightRule : Rules right 9 10 5 := by decide
theorem checked : Ticket 9 9 10 2 5 0 5 5 0 15 15 := by
  refine ⟨left,right,105,leftRule,rightRule,by decide,by decide,by decide,?_⟩
  intro z x y w lo hi total cap other bound
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.N10P2Q5
#print axioms Cached8101.Cross.LinearBudget.N10P2Q5.checked
