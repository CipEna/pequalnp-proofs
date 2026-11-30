import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K7P1Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,6,12,6⟩,⟨⟨72,0,51,8,24,0,16,378,96,762,762⟩,38,16,16,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,762⟩,0,0,0,0,0⟩,762⟩
theorem valid0 : Checked c0 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 11 1 4 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K7P1Q4
#print axioms Cached8101.Cross.BlockBudget.Eleven911K7P1Q4.checked
