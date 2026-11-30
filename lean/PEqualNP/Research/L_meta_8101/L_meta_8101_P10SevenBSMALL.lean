import PEqualNP.Research.L_meta_8101.L_meta_8101_P10GuardedSeven
namespace Cached8101.Cross.LinearBudget.SevenBSMALL
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def left : Weights := ⟨54,16,36,7,19,0,14,222,70,407,407⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
theorem leftRule : Rules left 7 9 2 := by decide
theorem rightRule : Rules right 7 10 3 := by decide
theorem checked : SevenTicket .right 6 8 := by
  refine ⟨left,right,0,leftRule,rightRule,by unfold bonusOK; decide,?_⟩
  intro z x y w lo hi total cap other ga gb bound
  simp only [guard] at ga gb
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.SevenBSMALL
#print axioms Cached8101.Cross.LinearBudget.SevenBSMALL.checked
