import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBankH6
namespace Cached8101.Cross.BlockBudget.LowBank18
theorem checked:BankOK bound 9 6 5 3 5 9:=by
  constructor
  · decide +kernel
  · intro h;change At h.val;fin_cases h
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
end Cached8101.Cross.BlockBudget.LowBank18
#print axioms Cached8101.Cross.BlockBudget.LowBank18.checked
