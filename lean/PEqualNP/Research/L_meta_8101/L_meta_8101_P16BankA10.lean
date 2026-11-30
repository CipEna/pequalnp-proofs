import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BankA10Data
namespace Cached8101.Cross.BlockBudget.TwelveA10
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : BankOK bound 10 7 4 2 12 2 := by decide +kernel
end Cached8101.Cross.BlockBudget.TwelveA10
#print axioms Cached8101.Cross.BlockBudget.TwelveA10.checked
