import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K9P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,8,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,102⟩,0,0,0,0,0⟩,⟨⟨38,0,40,2,9,17,0,120,204,86,102⟩,20,0,0,8,0⟩,102⟩
theorem valid0 : Checked c0 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 9 11 3 3 1 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.T21A911K9P3Q3.checked
