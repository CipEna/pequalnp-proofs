import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K8P1Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,9,3⟩,⟨⟨189,105,155,25,57,0,62,1225,264,360,660⟩,20,20,20,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,660⟩,0,0,0,0,0⟩,660⟩
theorem valid0 : Checked c0 8 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 1 4 1 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K8P1Q4
#print axioms Cached8101.Cross.BlockBudget.Eleven911K8P1Q4.checked
