import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K8P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,4,4,4⟩,⟨⟨46,0,56,2,14,28,4,96,64,234,651⟩,2,0,8,0,2⟩,⟨⟨59,0,56,5,21,28,10,156,76,417,651⟩,5,0,20,0,5⟩,651⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 3 3 0 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K8P3Q3
#print axioms Cached8101.Cross.BlockBudget.T99K8P3Q3.checked
