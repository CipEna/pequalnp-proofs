import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K6P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,12,12,12⟩,⟨⟨8334,8620,10344,1724,2703,0,6590,93156,11262,16218,38250⟩,754,1734,0,44,0⟩,⟨⟨11016,6630,7956,1326,3672,0,3060,92844,14688,22032,38250⟩,2346,4866,0,181,0⟩,38250⟩
theorem valid0 : Checked c0 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 9 1 1 2 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T99K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.T99K6P1Q1.checked
