import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K7P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,8,8,8⟩,⟨⟨3224,0,2634,384,1082,422,876,14547,4284,30686,30686⟩,1082,777,777,187,128⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30686⟩,0,0,0,0,0⟩,30686⟩
theorem valid0 : Checked c0 7 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 2 3 0 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.T99K7P2Q3.checked
