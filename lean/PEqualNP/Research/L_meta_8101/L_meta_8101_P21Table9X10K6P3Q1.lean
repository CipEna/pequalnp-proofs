import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K6P3Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,15,16,15⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2034⟩,0,0,0,0,0⟩,⟨⟨238,0,110,20,82,0,42,1200,312,2034,2034⟩,120,60,60,0,9⟩,2034⟩
theorem valid0 : Checked c0 6 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 10 3 1 0 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A910K6P3Q1
#print axioms Cached8101.Cross.BlockBudget.T21A910K6P3Q1.checked
