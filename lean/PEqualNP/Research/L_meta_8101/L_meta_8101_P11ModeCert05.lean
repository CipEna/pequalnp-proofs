import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert05
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨9,2,1,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨13,0,7,1,5,0,2,36,16,22,31⟩,2,0,1,0,0⟩,22⟩
theorem checked : CheckedFor .both val 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 7 9 10 2 2 1 ⟨9,2,1,2⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert05
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert05.checked
