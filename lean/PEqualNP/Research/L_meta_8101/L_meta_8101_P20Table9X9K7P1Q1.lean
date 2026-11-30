import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K7P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,10,10,10⟩,⟨⟨2100,1704,1988,284,660,0,744,21280,2880,3960,7368⟩,256,768,0,0,0⟩,⟨⟨1891,1673,2310,330,568,0,1098,19551,2646,3408,7368⟩,51,460,0,0,0⟩,7368⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 1 3 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K7P1Q1
#print axioms Cached8101.Cross.BlockBudget.Square20T99K7P1Q1.checked
