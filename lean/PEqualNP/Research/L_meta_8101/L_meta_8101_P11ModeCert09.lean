import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert09
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨7,1,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,30,0,25,25⟩,16,5,0,7,0⟩,0⟩
theorem checked : CheckedFor .left val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨7,1,3,3⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert09
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert09.checked
