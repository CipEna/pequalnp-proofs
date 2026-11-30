import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A1010K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,8,8,8⟩,⟨⟨136,0,90,12,44,11,26,612,184,1272,1272⟩,48,36,36,6,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1272⟩,0,0,0,0,0⟩,1272⟩
theorem valid0 : Checked c0 8 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 10 10 2 4 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A1010K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.T21A1010K8P2Q4.checked
