import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K8P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,4,8,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,60⟩,0,0,0,0,0⟩,⟨⟨20,0,16,2,6,2,5,78,28,36,60⟩,2,2,3,0,1⟩,60⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 3 2 1 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K8P3Q2
#print axioms Cached8101.Cross.BlockBudget.Next910K8P3Q2.checked
