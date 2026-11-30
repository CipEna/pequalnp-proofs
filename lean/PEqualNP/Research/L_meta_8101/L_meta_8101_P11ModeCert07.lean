import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert07
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨6,2,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,60,0,56,56⟩,20,4,9,2,0⟩,0⟩
theorem checked : CheckedFor .left val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨6,2,4,2⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert07
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert07.checked
