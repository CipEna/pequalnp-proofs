import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K7P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,8,12,8⟩,⟨⟨59,54,63,9,17,0,26,504,84,102,210⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,210⟩,0,0,0,0,0⟩,210⟩
theorem valid0 : Checked c0 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 10 1 3 1 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T910K7P1Q3
#print axioms Cached8101.Cross.BlockBudget.T910K7P1Q3.checked
