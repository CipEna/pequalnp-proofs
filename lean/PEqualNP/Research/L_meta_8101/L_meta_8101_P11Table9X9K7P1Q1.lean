import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K7P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,8,8,8⟩,⟨⟨9363,5868,10269,1467,2952,0,4528,82152,12822,17712,35970⟩,978,2934,0,0,0⟩,⟨⟨9712,5795,10332,1476,3043,0,4410,82656,13338,18258,35970⟩,984,3061,0,0,0⟩,35970⟩
theorem valid0 : Checked c0 7 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 1 3 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K7P1Q1
#print axioms Cached8101.Cross.BlockBudget.T99K7P1Q1.checked
