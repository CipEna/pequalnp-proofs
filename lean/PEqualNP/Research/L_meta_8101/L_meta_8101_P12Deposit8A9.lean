import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9H0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9H3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9H6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9Data
namespace Cached8101.Cross.BlockBudget.Deposit8A9
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem checked : BankOK bound 9 8 3 2 15 6:=by
  constructor
  · decide +kernel
  · intro h; change At h.val; fin_cases h
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
theorem mono : ∀z:Fin 16,∀o:Fin 7,BankMon bound 2 8 z o:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit8A9
