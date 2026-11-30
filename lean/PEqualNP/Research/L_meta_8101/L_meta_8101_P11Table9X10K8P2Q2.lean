import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K8P2Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,8,4⟩,⟨⟨1391,258,1926,321,428,107,1284,8346,1926,2568,6900⟩,0,63,0,0,0⟩,⟨⟨2860,0,1932,276,970,372,711,9384,3780,4332,6900⟩,0,276,0,0,0⟩,6900⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 2 2 2 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T910K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.T910K8P2Q2.checked
