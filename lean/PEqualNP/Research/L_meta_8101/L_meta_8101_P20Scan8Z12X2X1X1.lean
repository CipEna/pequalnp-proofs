import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SingleNumbers
namespace Cached8101.Cross.BlockBudget.Owners20.Single.P20Scan8Z12X2X1X1
set_option maxRecDepth 120000
set_option maxHeartbeats 48000000
abbrev D:Caps:=⟨12,2,1,1⟩
def out:List Signature:=[⟨8,1,2,14,1,0⟩,⟨8,1,2,14,2,0⟩,⟨8,1,3,14,2,0⟩]
theorem complete:scan D out:=by decide +kernel
end Cached8101.Cross.BlockBudget.Owners20.Single.P20Scan8Z12X2X1X1
#print axioms Cached8101.Cross.BlockBudget.Owners20.Single.P20Scan8Z12X2X1X1.complete
