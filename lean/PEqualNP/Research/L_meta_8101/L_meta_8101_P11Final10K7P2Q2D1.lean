import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert01
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeCert03
namespace Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D1
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 7 9 10 2 2 1 ⟨9,1,1,3⟩) : False := by
  obtain ⟨kind,seen⟩:=hasKind K C.mixedSize
  cases kind with
  | left =>
    exact C.byCost seen P11ModeCert00.checked P11ModeCert00.cuts1
  | right =>
    exact C.byCost seen P11ModeCert01.checked P11ModeCert01.cuts1
  | both =>
    exact C.byCost seen P11ModeCert03.checked P11ModeCert03.cuts0
end Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D1
#print axioms Cached8101.Cross.BlockBudget.P11Final10K7P2Q2D1.closed
