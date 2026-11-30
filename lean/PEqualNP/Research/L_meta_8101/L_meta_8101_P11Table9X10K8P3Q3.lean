import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K8P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,8,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2416⟩,0,0,0,0,0⟩,⟨⟨336,0,152,26,128,78,52,924,416,2416,2416⟩,46,0,102,0,23⟩,2416⟩
theorem valid0 : Checked c0 8 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 10 3 3 0 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T910K8P3Q3
#print axioms Cached8101.Cross.BlockBudget.T910K8P3Q3.checked
