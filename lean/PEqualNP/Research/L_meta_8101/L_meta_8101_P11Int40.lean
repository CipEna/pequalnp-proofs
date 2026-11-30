import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Partners
namespace Cached8101.Cross.BlockBudget.P11Int40
set_option maxHeartbeats 30000000
set_option maxRecDepth 150000
theorem checked : ¬SmallProfile BankA10.bound 10 6 3 2 0 ⟨5,4,4,1⟩ := by
  apply exclude
  decide +kernel
end Cached8101.Cross.BlockBudget.P11Int40
#print axioms Cached8101.Cross.BlockBudget.P11Int40.checked
