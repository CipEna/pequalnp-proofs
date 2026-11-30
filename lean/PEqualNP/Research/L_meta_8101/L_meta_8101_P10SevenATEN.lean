import PEqualNP.Research.L_meta_8101.L_meta_8101_P10GuardedSeven
namespace Cached8101.Cross.LinearBudget.SevenATEN
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
def right : Weights := ⟨18,0,15,3,6,0,13,81,24,159,159⟩
theorem leftRule : Rules left 7 9 2 := by decide
theorem rightRule : Rules right 7 10 3 := by decide
theorem checked : SevenTicket .left 10 10 := by
  refine ⟨left,right,0,leftRule,rightRule,by unfold bonusOK; decide,?_⟩
  intro z x y w lo hi total cap other ga gb bound
  simp only [guard] at ga gb
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.SevenATEN
#print axioms Cached8101.Cross.LinearBudget.SevenATEN.checked
