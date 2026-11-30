import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,6,6,6⟩,⟨⟨4488,0,3138,408,1428,311,816,20796,6120,42616,42616⟩,1604,1200,1200,180,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,42616⟩,0,0,0,0,0⟩,42616⟩
theorem valid0 : Checked c0 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 10 10 2 4 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T1010K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.T1010K8P2Q4.checked
