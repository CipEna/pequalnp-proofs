import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K7P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,8,8,8⟩,⟨⟨9450,5723,10206,1458,2970,0,4428,81648,12960,17820,35970⟩,972,3025,0,0,0⟩,⟨⟨9625,5940,10395,1485,3025,0,4510,83160,13200,18150,35970⟩,990,2970,0,0,0⟩,35970⟩
theorem valid0 : Checked c0 7 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 1 3 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K7P1Q1
#print axioms Cached8101.Cross.BlockBudget.Next99K7P1Q1.checked
