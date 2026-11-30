import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K9P1Q6
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,4,0⟩,⟨⟨112,0,0,17,31,0,48,630,162,1623,1623⟩,58,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1623⟩,0,0,0,0,0⟩,1623⟩
theorem valid0 : Checked c0 9 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 9 10 1 6 0 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A910K9P1Q6
#print axioms Cached8101.Cross.BlockBudget.T21A910K9P1Q6.checked
