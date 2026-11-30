import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,4,8,4⟩,⟨⟨1449,2205,2520,315,441,0,1218,20160,2016,2646,6426⟩,0,0,0,0,0⟩,⟨⟨2424,0,1798,226,760,298,524,8166,3328,3780,6426⟩,0,236,0,0,0⟩,6426⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 1 2 3 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.Next910K8P1Q2.checked
