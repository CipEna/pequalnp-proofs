import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenSquareTicket
namespace Cached8101.Cross.LinearBudget.SquareSevenBSMALL
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def left : Weights := ⟨408,8,296,73,177,75,284,1500,462,3779,3779⟩
def right : Weights := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
theorem leftRule : Rules left 7 9 4 := by decide
theorem rightRule : Rules right 7 9 4 := by decide
theorem checked : SevenSquareTicket .right 0 12 := by
  refine ⟨left,right,0,leftRule,rightRule,by unfold bonusOK; decide,?_⟩
  intro z x y w lo hi total cap other ga gb bound
  simp only [guard] at ga gb
  simp only [left,right,need,pay] at bound
  omega
end Cached8101.Cross.LinearBudget.SquareSevenBSMALL
#print axioms Cached8101.Cross.LinearBudget.SquareSevenBSMALL.checked
