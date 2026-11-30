import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K8P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,5,5,5⟩,⟨⟨1890,1585,2409,317,594,0,1038,19272,2592,3564,7368⟩,169,507,0,0,0⟩,⟨⟨2101,1178,2196,297,634,0,804,17568,2934,3804,7368⟩,138,721,0,0,0⟩,7368⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 1 4 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K8P1Q1
#print axioms Cached8101.Cross.BlockBudget.Square20T99K8P1Q1.checked
