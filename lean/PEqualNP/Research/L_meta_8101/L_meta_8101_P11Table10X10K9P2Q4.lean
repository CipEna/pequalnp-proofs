import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K9P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨40,0,21,3,15,5,6,159,50,76,105⟩,10,12,12,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,105⟩,0,0,0,0,0⟩,105⟩
theorem valid0 : Checked c0 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 10 10 2 4 1 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T1010K9P2Q4
#print axioms Cached8101.Cross.BlockBudget.T1010K9P2Q4.checked
