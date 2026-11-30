import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,4,8,4⟩,⟨⟨280,0,194,30,100,0,60,1401,360,3144,3144⟩,138,71,71,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3144⟩,0,0,0,0,0⟩,3144⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 2 4 0 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.Next910K8P2Q4.checked
