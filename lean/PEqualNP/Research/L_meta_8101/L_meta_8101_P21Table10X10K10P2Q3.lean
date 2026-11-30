import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A1010K10P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,0,0⟩,⟨⟨0,14,0,6,0,0,0,228,300,96,150⟩,64,0,0,22,0⟩,⟨⟨0,0,0,6,0,0,0,150,300,54,150⟩,34,0,0,13,0⟩,150⟩
theorem valid0 : Checked c0 10 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 10 10 10 2 3 3 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A1010K10P2Q3
#print axioms Cached8101.Cross.BlockBudget.T21A1010K10P2Q3.checked
