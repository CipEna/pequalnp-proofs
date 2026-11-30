import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K7P1Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,10,12,10⟩,⟨⟨124,0,84,14,43,4,30,615,162,1254,1254⟩,56,27,27,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1254⟩,0,0,0,0,0⟩,1254⟩
theorem valid0 : Checked c0 7 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 10 1 4 0 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A910K7P1Q4
#print axioms Cached8101.Cross.BlockBudget.T21A910K7P1Q4.checked
