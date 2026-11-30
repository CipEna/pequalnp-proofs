import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert01
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert04
namespace Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D2
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 7 9 10 2 2 1 ⟨9,1,2,2⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    exact C.byCost seen P11ModeCert00.checked P11ModeCert00.cuts2
  | right =>
    exact C.byCost seen P11ModeCert01.checked P11ModeCert01.cuts2
  | both =>
    exact C.byCost seen P11ModeCert04.checked P11ModeCert04.cuts0
end Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D2
#print axioms Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D2.closed
