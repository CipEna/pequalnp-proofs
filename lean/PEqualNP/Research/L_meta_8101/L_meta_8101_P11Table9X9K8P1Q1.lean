import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K8P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,4,4,4⟩,⟨⟨45,28,63,9,15,0,34,441,60,78,180⟩,0,17,0,0,0⟩,⟨⟨69,20,63,9,27,0,26,441,84,102,180⟩,0,25,0,0,0⟩,180⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 1 4 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K8P1Q1
#print axioms Cached8101.Cross.BlockBudget.T99K8P1Q1.checked
