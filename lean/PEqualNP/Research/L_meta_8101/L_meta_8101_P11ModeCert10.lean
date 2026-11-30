import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert10
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨8,3,4,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨36,0,12,3,12,0,6,1512,48,1304,1352⟩,323,148,144,0,0⟩,0⟩
theorem checked : CheckedFor .left val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨7,3,4,0⟩ := by decide +kernel
theorem cuts1 : Cuts val 6 9 10 1 2 1 ⟨8,0,3,3⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert10
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert10.checked
