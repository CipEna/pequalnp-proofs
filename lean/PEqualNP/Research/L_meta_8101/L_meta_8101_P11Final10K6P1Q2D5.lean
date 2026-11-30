import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Int37
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert11
namespace Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D5
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 6 9 10 1 2 1 ⟨8,0,3,3⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    exact C.byCost seen P11ModeCert10.checked P11ModeCert10.cuts1
  | right =>
    exact C.byCost seen P11ModeCert11.checked P11ModeCert11.cuts5
  | both =>
    have perm:=allowedKind K C.owns C.prefers C.tight seen
    exact C.flip.byInteger perm.2 BankA10.checked (by decide) P11Int37.checked
end Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D5
#print axioms Cached8101.Cross.BlockBudget.P11Final10K6P1Q2D5.closed
