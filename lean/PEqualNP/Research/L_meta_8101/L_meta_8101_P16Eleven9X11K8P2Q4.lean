import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,9,3⟩,⟨⟨306,0,216,32,114,11,64,1512,384,3414,3414⟩,152,82,82,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3414⟩,0,0,0,0,0⟩,3414⟩
theorem valid0 : Checked c0 8 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 2 4 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.Eleven911K8P2Q4.checked
