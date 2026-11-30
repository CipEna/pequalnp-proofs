import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K9P2Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,0,0,0⟩,⟨⟨144,64,0,16,40,0,0,672,1152,240,432⟩,0,0,0,0,0⟩,⟨⟨5,44,0,20,1,0,0,624,915,192,432⟩,103,0,0,31,0⟩,432⟩
theorem valid0 : Checked c0 9 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 9 9 2 2 3 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K9P2Q2
#print axioms Cached8101.Cross.BlockBudget.Square20T99K9P2Q2.checked
