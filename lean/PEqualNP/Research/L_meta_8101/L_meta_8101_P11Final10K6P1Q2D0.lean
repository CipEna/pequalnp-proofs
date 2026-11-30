import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert07
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert12
namespace Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D0
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 6 9 10 1 2 1 ⟨6,2,4,2⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    exact C.byCost seen P11ModeCert07.checked P11ModeCert07.cuts0
  | right =>
    exact C.byCost seen P11ModeCert11.checked P11ModeCert11.cuts0
  | both =>
    exact C.byCost seen P11ModeCert12.checked P11ModeCert12.cuts0
end Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D0
#print axioms Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D0.closed
