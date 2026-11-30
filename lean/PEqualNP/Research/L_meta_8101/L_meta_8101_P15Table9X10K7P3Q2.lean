import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K7P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,8,12,8⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2877⟩,0,0,0,0,0⟩,⟨⟨336,0,221,33,102,12,81,1521,468,2877,2877⟩,102,66,66,12,30⟩,2877⟩
theorem valid0 : Checked c0 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 10 3 2 0 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K7P3Q2
#print axioms Cached8101.Cross.BlockBudget.Next910K7P3Q2.checked
