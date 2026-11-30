import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K9P5Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,8,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,54⟩,0,0,0,0,0⟩,⟨⟨3,0,6,1,0,0,0,33,54,54,54⟩,0,0,0,0,0⟩,54⟩
theorem valid0 : Checked c0 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 9 11 5 2 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K9P5Q2
#print axioms Cached8101.Cross.BlockBudget.T21A911K9P5Q2.checked
