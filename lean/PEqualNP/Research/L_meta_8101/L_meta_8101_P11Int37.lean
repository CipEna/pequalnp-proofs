import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Projection
namespace Cached8101.Cross.BlockBudget.P11Int37
set_option maxHeartbeats 30000000
set_option maxRecDepth 150000
theorem checked : ¬SmallProfile BankA10.bound 10 6 3 2 1 ⟨8,3,0,3⟩ := by
  apply noProjection
  decide +kernel
end Cached8101.Cross.BlockBudget.P11Int37
#print axioms Cached8101.Cross.BlockBudget.P11Int37.checked
