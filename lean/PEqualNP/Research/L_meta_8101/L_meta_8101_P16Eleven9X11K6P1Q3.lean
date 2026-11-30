import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,7,7,7⟩,⟨⟨0,0,0,0,0,0,0,18,0,18,18⟩,3,2,2,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,18⟩,0,0,0,0,0⟩,18⟩
theorem valid0 : Checked c0 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,7,15,7⟩,⟨⟨81,0,36,6,45,19,9,288,81,603,603⟩,30,0,42,0,10⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,603⟩,0,0,0,0,0⟩,603⟩
theorem valid1 : Checked c1 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨7,4,7,9⟩,⟨⟨12,0,6,1,6,0,2,66,12,114,114⟩,8,5,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,114⟩,0,0,0,0,0⟩,114⟩
theorem valid2 : Checked c2 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨7,9,7,4⟩,⟨⟨12,0,6,1,6,0,2,66,12,114,114⟩,8,5,5,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,114⟩,0,0,0,0,0⟩,114⟩
theorem valid3 : Checked c3 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨6,0,6,3⟩]
def tickets : List Cert := [c0,c1,c2,c3]
theorem checked : Table leftOver 6 9 11 1 3 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.Eleven911K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.Eleven911K6P1Q3.checked
