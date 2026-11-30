import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ModeBudget
namespace Cached8101.Cross.BlockBudget.P11ModeCert01
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
def val : Cert := ⟨⟨11,2,2,3⟩,⟨⟨0,0,0,0,0,0,0,42,0,36,36⟩,14,6,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem checked : CheckedFor .right val 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by unfold LinearBudget.bonusOK; decide⟩
theorem cuts0 : Cuts val 7 9 10 2 2 1 ⟨8,2,2,2⟩ := by decide +kernel
theorem cuts1 : Cuts val 7 9 10 2 2 1 ⟨9,1,1,3⟩ := by decide +kernel
theorem cuts2 : Cuts val 7 9 10 2 2 1 ⟨9,1,2,2⟩ := by decide +kernel
theorem cuts3 : Cuts val 7 9 10 2 2 1 ⟨9,2,1,2⟩ := by decide +kernel
theorem cuts4 : Cuts val 7 9 10 2 2 1 ⟨10,1,1,2⟩ := by decide +kernel
theorem cuts5 : Cuts val 7 9 10 2 2 1 ⟨11,1,1,1⟩ := by decide +kernel
end Cached8101.Cross.BlockBudget.P11ModeCert01
#print axioms Cached8101.Cross.BlockBudget.P11ModeCert01.checked
