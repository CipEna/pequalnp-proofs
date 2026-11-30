import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Filters
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TagBank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10Data
namespace Cached8101.Cross.BlockBudget.P16Test01
open Filter16
set_option maxHeartbeats 100000000
set_option maxRecDepth 120000
theorem h0:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 0:=by decide +kernel
theorem h1:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 1:=by decide +kernel
theorem h2:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 2:=by decide +kernel
theorem h3:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 3:=by decide +kernel
theorem h4:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 4:=by decide +kernel
theorem h5:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 5:=by decide +kernel
theorem h6:row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ 6:=by decide +kernel
theorem checked:∀h:Fin 7,row 1 BankA10.bound TagBank.bound true 10 6 3 ⟨6,3,3,3⟩ h:=by
  intro h;fin_cases h
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
end Cached8101.Cross.BlockBudget.P16Test01
#print axioms Cached8101.Cross.BlockBudget.P16Test01.checked
