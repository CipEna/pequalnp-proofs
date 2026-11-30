import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Int38
namespace Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D0
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 6 9 10 2 2 0 ⟨5,3,3,3⟩) : False := by
  exact C.flip.byInteger (emptyMode K C.flip.mixedSize) BankA10.checked (by decide) P11Int38.checked
end Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D0
#print axioms Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D0.closed
