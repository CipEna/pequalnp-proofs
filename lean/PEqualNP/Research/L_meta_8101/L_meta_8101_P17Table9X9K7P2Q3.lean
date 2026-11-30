import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K7P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,10,10,10⟩,⟨⟨1514,0,1285,190,506,213,468,6750,2016,14384,14384⟩,456,304,304,76,76⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,14384⟩,0,0,0,0,0⟩,14384⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 2 3 0 5 5 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square17T99K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.Square17T99K7P2Q3.checked
