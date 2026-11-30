import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K8P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨12,5,5,5⟩,⟨⟨11,3,6,1,4,1,2,36,14,16,24⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,24⟩,0,0,0,0,0⟩,24⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨15,2,2,2⟩,⟨⟨29,3,24,3,11,1,6,162,36,88,124⟩,22,12,12,4,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,124⟩,0,0,0,0,0⟩,124⟩
theorem valid1 : Checked c1 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1]
theorem checked : Table leftOver 8 9 9 2 3 1 5 5 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.Square17T99K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.Square17T99K8P2Q3.checked
