import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert11
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨8,4,4,3⟩,⟨⟨0,2,0,0,0,0,0,21,0,10,10⟩,2,1,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem checked : CheckedFor .right val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨6,2,4,2⟩ := by decide +kernel
theorem cuts1 : Cuts val 6 9 10 1 2 1 ⟨6,3,4,1⟩ := by decide +kernel
theorem cuts2 : Cuts val 6 9 10 1 2 1 ⟨6,4,4,0⟩ := by decide +kernel
theorem cuts3 : Cuts val 6 9 10 1 2 1 ⟨7,1,3,3⟩ := by decide +kernel
theorem cuts4 : Cuts val 6 9 10 1 2 1 ⟨7,3,4,0⟩ := by decide +kernel
theorem cuts5 : Cuts val 6 9 10 1 2 1 ⟨8,0,3,3⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert11
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert11.checked
