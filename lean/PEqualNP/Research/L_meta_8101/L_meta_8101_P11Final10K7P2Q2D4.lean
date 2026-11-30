import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Int14
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert01
namespace Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D4
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 7 9 10 2 2 1 ⟨10,1,1,2⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    exact C.byCost seen P11ModeCert00.checked P11ModeCert00.cuts4
  | right =>
    exact C.byCost seen P11ModeCert01.checked P11ModeCert01.cuts4
  | both =>
    have perm:=allowedKind K C.owns C.prefers C.tight seen
    exact C.byInteger perm.1 BankA9.checked (by decide) P11Int14.checked
end Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D4
#print axioms Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D4.closed
