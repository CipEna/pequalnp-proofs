import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K7P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,8,8,8⟩,⟨⟨163590,195615,229026,32718,54453,0,123550,1832208,218274,284172,655515⟩,231,693,0,0,0⟩,⟨⟨191556,0,175311,24291,61632,34146,59130,757146,259848,371343,655515⟩,28758,28758,0,9586,0⟩,655515⟩
theorem valid0 : Checked c0 7 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 2 2 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.T99K7P1Q2.checked
