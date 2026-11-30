import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9H7
namespace Cached8101.Cross.BlockBudget.BankA9
set_option maxRecDepth 60000
theorem checked : BankOK bound 9 7 4 4 11 9 := by
  constructor
  · decide +kernel
  · intro h; change At h.val
    fin_cases h
    · exact atH0
    · exact atH1
    · exact atH2
    · exact atH3
    · exact atH4
    · exact atH5
    · exact atH6
    · exact atH7
end Cached8101.Cross.BlockBudget.BankA9
#print axioms Cached8101.Cross.BlockBudget.BankA9.checked
