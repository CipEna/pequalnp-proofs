import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBankH7
namespace Cached8101.Cross.BlockBudget.SquareBank17
theorem checked:BankOK bound 9 7 5 3 12 6:=by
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
    · exact h7
end Cached8101.Cross.BlockBudget.SquareBank17
#print axioms Cached8101.Cross.BlockBudget.SquareBank17.checked
