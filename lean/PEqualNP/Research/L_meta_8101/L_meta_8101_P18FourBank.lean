import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourBankH6
namespace Cached8101.Cross.BlockBudget.FourBank18
theorem checked:BankOK bound 9 6 5 3 6 7:=by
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
end Cached8101.Cross.BlockBudget.FourBank18
#print axioms Cached8101.Cross.BlockBudget.FourBank18.checked
