import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K8P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,5,5,5⟩,⟨⟨1564,1530,2142,306,493,0,1122,17136,2142,2958,6630⟩,102,306,0,0,0⟩,⟨⟨2206,858,1953,279,742,0,698,15624,2928,3672,6630⟩,93,816,0,0,0⟩,6630⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 1 4 5 5 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Square17T99K8P1Q1
#print axioms Cached8101.Cross.BlockBudget.Square17T99K8P1Q1.checked
