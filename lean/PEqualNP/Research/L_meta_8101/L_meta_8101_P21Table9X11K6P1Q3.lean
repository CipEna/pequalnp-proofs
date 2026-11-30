import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,8,8,8⟩,⟨⟨0,0,0,0,0,0,0,30,0,30,30⟩,5,3,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,30⟩
theorem valid0 : Checked c0 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,8,16,8⟩,⟨⟨144,21,72,12,72,15,24,576,144,1026,1026⟩,39,0,60,0,13⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1026⟩,0,0,0,0,0⟩,1026⟩
theorem valid1 : Checked c1 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨7,5,7,12⟩,⟨⟨12,5,6,1,6,0,2,78,12,96,96⟩,5,5,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,96⟩,0,0,0,0,0⟩,96⟩
theorem valid2 : Checked c2 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨7,12,7,6⟩,⟨⟨156,0,74,13,78,0,26,852,156,1476,1476⟩,103,70,70,5,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1476⟩,0,0,0,0,0⟩,1476⟩
theorem valid3 : Checked c3 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨7,2,7,2⟩,⟨⟨0,0,3,0,0,0,0,12,0,6,6⟩,1,0,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid4 : Checked c4 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨5,2,7,5⟩,⟨⟨12,0,6,1,6,0,2,48,12,96,96⟩,5,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,96⟩,0,0,0,0,0⟩,96⟩
theorem valid5 : Checked c5 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨7,2,5,5⟩,⟨⟨0,0,0,0,0,0,0,5,0,6,6⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid6 : Checked c6 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨6,0,6,4⟩,⟨6,0,7,3⟩,⟨6,1,6,3⟩,⟨7,0,6,3⟩]
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6]
theorem checked : Table leftOver 6 9 11 1 3 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
end Cached8101.Cross.BlockBudget.T21A911K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.T21A911K6P1Q3.checked
