import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K8P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,5,8,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,27⟩,0,0,0,0,0⟩,⟨⟨8,1,8,1,2,1,3,36,12,15,27⟩,0,0,0,0,0⟩,27⟩
theorem valid0 : Checked c0 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 3 2 1 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A910K8P3Q2
#print axioms Cached8101.Cross.BlockBudget.T21A910K8P3Q2.checked
