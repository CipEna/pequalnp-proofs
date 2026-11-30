import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Int39
namespace Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D1
set_option maxHeartbeats 750000
theorem closed {K f S c} (C : State K f S c 6 9 10 2 2 0 ⟨5,4,3,2⟩) : False := by
  exact C.flip.byInteger (emptyMode K C.flip.mixedSize) BankA10.checked (by decide) P11Int39.checked
end Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D1
#print axioms Cached8101.Cross.BlockBudget.P11Final10K6P2Q2D1.closed
