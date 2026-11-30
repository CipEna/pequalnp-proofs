import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Partners
namespace Cached8101.Cross.BlockBudget.P11Int18
set_option maxHeartbeats 30000000
set_option maxRecDepth 150000
theorem checked : ¬SmallProfile BankA9.bound 9 6 3 2 0 ⟨5,3,3,2⟩ := by
  apply exclude
  decide +kernel
end Cached8101.Cross.BlockBudget.P11Int18
#print axioms Cached8101.Cross.BlockBudget.P11Int18.checked
