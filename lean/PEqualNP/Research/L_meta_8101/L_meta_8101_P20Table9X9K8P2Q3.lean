import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K8P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,5,5,5⟩,⟨⟨11,3,6,1,4,1,2,36,14,16,24⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,24⟩,0,0,0,0,0⟩,24⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨14,2,1,1⟩,⟨⟨61,15,30,6,25,0,12,393,72,204,273⟩,66,27,27,12,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,273⟩,0,0,0,0,0⟩,273⟩
theorem valid1 : Checked c1 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨14,0,0,2⟩,⟨⟨0,6,0,0,0,0,0,48,0,30,30⟩,20,0,0,5,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,30⟩
theorem valid2 : Checked c2 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨14,0,2,0⟩,⟨⟨0,0,3,0,0,0,0,3,0,3,3⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3⟩,0,0,0,0,0⟩,3⟩
theorem valid3 : Checked c3 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨15,0,0,1⟩,⟨⟨0,6,0,0,0,0,0,48,0,30,30⟩,20,0,0,5,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,30⟩
theorem valid4 : Checked c4 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨15,0,1,0⟩,⟨⟨0,0,3,0,0,0,0,3,0,3,3⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3⟩,0,0,0,0,0⟩,3⟩
theorem valid5 : Checked c5 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨15,1,0,0⟩,⟨⟨0,13,78,2,0,0,16,183,0,114,138⟩,74,0,0,19,0⟩,⟨⟨0,0,24,0,0,0,0,24,0,24,138⟩,8,0,0,0,0⟩,138⟩
theorem valid6 : Checked c6 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨16,0,0,0⟩,⟨⟨0,0,3,0,0,0,0,3,0,3,3⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3⟩,0,0,0,0,0⟩,3⟩
theorem valid7 : Checked c7 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨14,0,1,1⟩]
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked : Table leftOver 8 9 9 2 3 1 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
end Cached8101.Cross.BlockBudget.Square20T99K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.Square20T99K8P2Q3.checked
