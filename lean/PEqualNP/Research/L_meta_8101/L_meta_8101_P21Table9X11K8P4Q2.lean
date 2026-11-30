import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K8P4Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,4,12,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2976⟩,0,0,0,0,0⟩,⟨⟨384,0,284,36,96,39,108,1638,576,2976,2976⟩,48,30,30,6,3⟩,2976⟩
theorem valid0 : Checked c0 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 4 2 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K8P4Q2
#print axioms Cached8101.Cross.BlockBudget.T21A911K8P4Q2.checked
