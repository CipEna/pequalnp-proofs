import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K7P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,6,12,6⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1206⟩,0,0,0,0,0⟩,⟨⟨136,0,81,14,40,0,34,684,192,1206,1206⟩,44,24,24,4,0⟩,1206⟩
theorem valid0 : Checked c0 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 11 3 2 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K7P3Q2
#print axioms Cached8101.Cross.BlockBudget.Eleven911K7P3Q2.checked
