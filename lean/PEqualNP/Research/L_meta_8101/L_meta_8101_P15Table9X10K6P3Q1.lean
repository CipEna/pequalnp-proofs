import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next910K6P3Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,12,15,12⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,204⟩,0,0,0,0,0⟩,⟨⟨24,0,11,2,8,0,4,120,32,204,204⟩,12,6,6,0,0⟩,204⟩
theorem valid0 : Checked c0 6 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 10 3 1 0 4 4 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next910K6P3Q1
#print axioms Cached8101.Cross.BlockBudget.Next910K6P3Q1.checked
