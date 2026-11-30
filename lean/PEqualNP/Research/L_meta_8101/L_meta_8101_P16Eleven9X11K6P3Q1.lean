import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K6P3Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,9,15,9⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,267⟩,0,0,0,0,0⟩,⟨⟨27,0,18,3,9,0,6,186,36,267,267⟩,16,6,6,0,0⟩,267⟩
theorem valid0 : Checked c0 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 11 3 1 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Eleven911K6P3Q1
#print axioms Cached8101.Cross.BlockBudget.Eleven911K6P3Q1.checked
