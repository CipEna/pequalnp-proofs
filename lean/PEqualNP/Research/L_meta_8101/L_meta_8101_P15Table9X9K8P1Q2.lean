import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,4,4⟩,⟨⟨19059,8278,16821,2403,7527,0,6730,134568,23064,27870,48060⟩,0,6140,0,0,0⟩,⟨⟨11265,0,14835,2370,3555,600,9080,62280,15420,20190,48060⟩,15,2370,45,0,15⟩,48060⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 2 3 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.Next99K8P1Q2.checked
