import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert12
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨6,4,4,2⟩,⟨⟨56,42,63,6,20,0,12,486,72,120,210⟩,18,0,9,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,120⟩
theorem checked : CheckedFor .both val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨6,2,4,2⟩ := by decide +kernel
theorem cuts1 : Cuts val 6 9 10 1 2 1 ⟨6,3,4,1⟩ := by decide +kernel
theorem cuts2 : Cuts val 6 9 10 1 2 1 ⟨6,4,4,0⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert12
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert12.checked
