import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K8P2Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,4,4⟩,⟨⟨860,0,420,84,356,0,168,3801,1008,9220,9220⟩,410,339,339,67,169⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,9220⟩,0,0,0,0,0⟩,9220⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 2 4 0 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K8P2Q4
#print axioms Cached8101.Cross.BlockBudget.Next99K8P2Q4.checked
