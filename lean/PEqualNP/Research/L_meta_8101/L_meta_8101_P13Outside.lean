import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13DepositEight
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000
theorem outside8:BankOutside Deposit8A8.bound 2 8 15 6:=by decide +kernel
theorem outside9:BankOutside Deposit8A9.bound 2 8 15 6:=by decide +kernel
theorem outside10:BankOutside Deposit8A10.bound 2 8 15 6:=by decide +kernel

end Cached8101.Cross.BlockBudget
