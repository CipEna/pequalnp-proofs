import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K9P1Q6
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,8,0⟩,⟨⟨40,0,0,5,13,0,12,210,54,525,525⟩,20,6,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,525⟩,0,0,0,0,0⟩,525⟩
theorem valid0 : Checked c0 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 9 11 1 6 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K9P1Q6
#print axioms Cached8101.Cross.BlockBudget.T21A911K9P1Q6.checked
