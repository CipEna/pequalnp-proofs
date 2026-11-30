import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,15,15,15⟩,⟨⟨2901,0,1964,357,984,271,864,14409,3834,26919,26919⟩,1251,477,477,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,26919⟩,0,0,0,0,0⟩,26919⟩
theorem valid0 : Checked c0 6 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 9 1 3 0 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.Square20T99K6P1Q3.checked
