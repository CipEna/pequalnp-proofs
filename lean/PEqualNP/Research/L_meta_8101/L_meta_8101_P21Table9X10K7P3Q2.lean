import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K7P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,10,12,10⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,15474⟩,0,0,0,0,0⟩,⟨⟨1833,0,1314,195,537,223,522,8172,2592,15474,15474⟩,450,270,270,60,50⟩,15474⟩
theorem valid0 : Checked c0 7 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 10 3 2 0 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A910K7P3Q2
#print axioms Cached8101.Cross.BlockBudget.T21A910K7P3Q2.checked
