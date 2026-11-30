import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenSquareTicket
namespace Cached8101.Cross.LinearBudget.SquareSevenBOTHSMALL
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def left : Weights := ⟨0,0,0,0,0,0,0,0,0,0,318⟩
def right : Weights := ⟨198,36,162,36,75,6,134,900,246,318,1854⟩
theorem leftRule : Rules left 7 9 4 := by decide
theorem rightRule : Rules right 7 9 4 := by decide
theorem checked : SevenSquareTicket .both 0 12 := by
  refine ⟨left,right,318,leftRule,rightRule,by unfold bonusOK; decide,?_⟩
  intro z x y w lo hi total cap other ga gb bound
  simp only [guard] at ga gb
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.SquareSevenBOTHSMALL
#print axioms Cached8101.Cross.LinearBudget.SquareSevenBOTHSMALL.checked
