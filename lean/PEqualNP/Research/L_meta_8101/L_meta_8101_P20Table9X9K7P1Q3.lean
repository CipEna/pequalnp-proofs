import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K7P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,10,10,10⟩,⟨⟨125,114,133,19,35,0,54,1064,180,222,450⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,450⟩,0,0,0,0,0⟩,450⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 3 1 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K7P1Q3
#print axioms Cached8101.Cross.BlockBudget.Square20T99K7P1Q3.checked
