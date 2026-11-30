import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BankH8
namespace Cached8101.Cross.BlockBudget.Cert17
theorem bankChecked:BankOK ThreeBank.bound 9 8 3 3 10 4:=by
  constructor
  · decide +kernel
  · intro h;change At h.val;fin_cases h
    · exact bankH0
    · exact bankH1
    · exact bankH2
    · exact bankH3
    · exact bankH4
    · exact bankH5
    · exact bankH6
    · exact bankH7
    · exact bankH8
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.bankChecked
