import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K8P1Q5
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,4,8,4⟩,⟨⟨40,0,29,5,13,0,12,210,54,480,480⟩,20,6,6,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,480⟩,0,0,0,0,0⟩,480⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 1 5 0 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K8P1Q5
#print axioms Cached8101.Cross.BlockBudget.Next910K8P1Q5.checked
