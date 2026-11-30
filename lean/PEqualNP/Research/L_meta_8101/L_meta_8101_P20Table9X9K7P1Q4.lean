import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K7P1Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,10,10,10⟩,⟨⟨250,0,207,38,70,3,108,1344,360,2850,2850⟩,110,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2850⟩,0,0,0,0,0⟩,2850⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 4 0 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square20T99K7P1Q4
#print axioms Cached8101.Cross.BlockBudget.Square20T99K7P1Q4.checked
