import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K8P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,4,12,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2160⟩,0,0,0,0,0⟩,⟨⟨744,0,396,54,228,91,120,2889,1032,1512,2160⟩,162,81,162,0,0⟩,2160⟩
theorem valid0 : Checked c0 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 3 2 1 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K8P3Q2
#print axioms Cached8101.Cross.BlockBudget.T21A911K8P3Q2.checked
