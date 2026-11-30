import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,8,4⟩,⟨⟨1725,2466,3000,375,525,0,1450,24000,2400,3150,7650⟩,0,159,0,0,0⟩,⟨⟨3052,0,1866,306,1108,399,864,9852,3888,4500,7650⟩,0,306,0,0,0⟩,7650⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 1 2 3 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T910K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.T910K8P1Q2.checked
