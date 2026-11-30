import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K7P1Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,10,10,10⟩,⟨⟨1034,0,843,154,296,0,432,5514,1476,11670,11670⟩,454,18,18,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,11670⟩,0,0,0,0,0⟩,11670⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 4 0 5 5 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square17T99K7P1Q4
#print axioms Cached8101.Cross.BlockBudget.Square17T99K7P1Q4.checked
