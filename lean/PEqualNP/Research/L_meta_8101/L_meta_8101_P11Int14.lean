import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Projection
namespace Cached8101.Cross.BlockBudget.P11Int14
set_option maxHeartbeats 30000000
set_option maxRecDepth 150000
theorem checked : ¬SmallProfile BankA9.bound 9 7 3 2 1 ⟨10,1,1,2⟩ := by
  apply noProjection
  decide +kernel
end Cached8101.Cross.BlockBudget.P11Int14
#print axioms Cached8101.Cross.BlockBudget.P11Int14.checked
