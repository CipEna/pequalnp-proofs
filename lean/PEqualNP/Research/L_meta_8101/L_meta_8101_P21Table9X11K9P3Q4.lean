import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K9P3Q4
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,0,8,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,12⟩,0,0,0,0,0⟩,⟨⟨4,0,0,0,1,0,0,6,12,12,12⟩,0,0,0,0,0⟩,12⟩
theorem valid0 : Checked c0 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨16,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,24⟩,0,0,0,0,0⟩,⟨⟨2,0,3,0,0,0,0,6,6,24,24⟩,2,0,0,1,1⟩,24⟩
theorem valid1 : Checked c1 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨12,0,4,0⟩,⟨13,0,3,0⟩,⟨14,0,2,0⟩]
def tickets : List Cert := [c0,c1]
theorem checked : Table leftOver 9 9 11 3 4 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.T21A911K9P3Q4
#print axioms Cached8101.Cross.BlockBudget.T21A911K9P3Q4.checked
