import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K8P4Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,9,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3089⟩,0,0,0,0,0⟩,⟨⟨299,0,164,23,92,0,46,1533,414,3089,3089⟩,159,85,85,16,0⟩,3089⟩
theorem valid0 : Checked c0 8 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 4 2 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K8P4Q2
#print axioms Cached8101.Cross.BlockBudget.Eleven911K8P4Q2.checked
