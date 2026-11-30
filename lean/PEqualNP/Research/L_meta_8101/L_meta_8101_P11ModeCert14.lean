import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert14
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨7,3,4,0⟩,⟨⟨12,30,38,6,3,0,30,297,18,45,135⟩,3,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,45⟩
theorem checked : CheckedFor .both val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨7,3,4,0⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert14
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert14.checked
