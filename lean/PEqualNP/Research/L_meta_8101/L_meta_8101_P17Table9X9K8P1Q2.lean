import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,5,5,5⟩,⟨⟨167,231,264,33,56,0,124,2112,222,288,660⟩,0,0,0,0,0⟩,⟨⟨188,0,210,24,62,36,60,840,252,372,660⟩,36,54,0,9,0⟩,660⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 2 3 5 5 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square17T99K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.Square17T99K8P1Q2.checked
