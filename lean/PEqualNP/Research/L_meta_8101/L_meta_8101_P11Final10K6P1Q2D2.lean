import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Int26
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert12
namespace Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D2
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 6 9 10 1 2 1 ⟨6,4,4,0⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    have perm:=allowedKind K C.owns C.prefers C.tight seen
    exact C.flip.byInteger perm.2 BankA10.checked (by decide) P11Int26.checked
  | right =>
    exact C.byCost seen P11ModeCert11.checked P11ModeCert11.cuts2
  | both =>
    exact C.byCost seen P11ModeCert12.checked P11ModeCert12.cuts2
end Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D2
#print axioms Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D2.closed
