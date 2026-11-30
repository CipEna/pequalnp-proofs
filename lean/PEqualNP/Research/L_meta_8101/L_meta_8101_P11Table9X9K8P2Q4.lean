import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,4,4,4⟩,⟨⟨3412,0,2400,480,1456,696,1576,12660,3912,34476,34476⟩,630,510,510,150,255⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,34476⟩,0,0,0,0,0⟩,34476⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 2 4 0 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.T99K8P2Q4.checked
