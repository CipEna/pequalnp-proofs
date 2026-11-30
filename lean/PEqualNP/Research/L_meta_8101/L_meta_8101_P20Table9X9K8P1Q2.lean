import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,5,5,5⟩,⟨⟨4177,4233,6072,759,1336,0,2660,48576,5682,7920,16980⟩,360,1080,0,0,0⟩,⟨⟨4840,0,4590,660,1510,0,1740,23640,6660,9060,16980⟩,540,1830,0,135,0⟩,16980⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 2 3 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.Square20T99K8P1Q2.checked
