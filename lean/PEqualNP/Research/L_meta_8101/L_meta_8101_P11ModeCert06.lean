import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert06
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨11,1,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨10,0,7,1,4,0,3,42,12,24,40⟩,5,0,3,0,0⟩,24⟩
theorem checked : CheckedFor .both val 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 7 9 10 2 2 1 ⟨11,1,1,1⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert06
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert06.checked
