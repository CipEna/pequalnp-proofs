import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert03
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨9,1,1,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨620,0,292,48,236,0,96,2226,768,1293,1677⟩,258,174,0,87,0⟩,1293⟩
theorem checked : CheckedFor .both val 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 7 9 10 2 2 1 ⟨9,1,1,3⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert03
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert03.checked
