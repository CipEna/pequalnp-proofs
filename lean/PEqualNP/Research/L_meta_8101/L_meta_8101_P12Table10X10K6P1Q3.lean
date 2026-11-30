import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,12,12,12⟩,⟨⟨27,0,18,3,9,0,6,168,36,267,267⟩,16,6,6,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,267⟩,0,0,0,0,0⟩,267⟩
theorem valid0 : Checked c0 6 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 10 10 1 3 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T1010K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.T1010K6P1Q3.checked
