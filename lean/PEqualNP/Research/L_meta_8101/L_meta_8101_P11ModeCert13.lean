import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert13
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨7,1,3,3⟩,⟨⟨20,10,12,2,8,0,4,135,24,48,80⟩,10,3,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,48⟩
theorem checked : CheckedFor .both val 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 6 9 10 1 2 1 ⟨7,1,3,3⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert13
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert13.checked
