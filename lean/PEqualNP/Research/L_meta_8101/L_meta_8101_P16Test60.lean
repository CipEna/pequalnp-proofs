import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Filters
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TagBank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9Data
namespace Cached8101.Cross.BlockBudget.P16Test60
open Filter16
set_option maxHeartbeats 100000000
set_option maxRecDepth 120000
theorem h0:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 0:=by decide +kernel
theorem h1:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 1:=by decide +kernel
theorem h2:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 2:=by decide +kernel
theorem h3:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 3:=by decide +kernel
theorem h4:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 4:=by decide +kernel
theorem h5:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 5:=by decide +kernel
theorem h6:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 6:=by decide +kernel
theorem h7:row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ 7:=by decide +kernel
theorem checked:∀h:Fin 8,row 5 BankA9.bound TagBank.bound false 9 7 3 ⟨10,0,3,2⟩ h:=by
  intro h;fin_cases h
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
end Cached8101.Cross.BlockBudget.P16Test60
#print axioms Cached8101.Cross.BlockBudget.P16Test60.checked
