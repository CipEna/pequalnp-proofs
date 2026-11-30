import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,8,4⟩,⟨⟨368,0,240,40,149,34,94,1560,438,3824,3824⟩,140,120,120,25,60⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3824⟩,0,0,0,0,0⟩,3824⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 2 4 0 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T910K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.T910K8P2Q4.checked
