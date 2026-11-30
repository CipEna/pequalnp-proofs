import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K7P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,9,9,9⟩,⟨⟨154,0,62,12,64,19,24,456,180,1078,1078⟩,28,14,14,0,7⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1078⟩,0,0,0,0,0⟩,1078⟩
theorem valid0 : Checked c0 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,90,0,147,147⟩,21,9,9,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,147⟩,0,0,0,0,0⟩,147⟩
theorem valid1 : Checked c1 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨11,3,3,7⟩,⟨⟨1903,0,576,144,823,0,288,9471,2160,20934,20934⟩,1455,921,0,242,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,20934⟩,0,0,0,0,0⟩,20934⟩
theorem valid2 : Checked c2 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨11,3,7,3⟩,⟨⟨561,0,261,48,201,91,96,1818,720,4140,4140⟩,111,0,153,0,37⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,4140⟩,0,0,0,0,0⟩,4140⟩
theorem valid3 : Checked c3 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨11,7,3,3⟩,⟨⟨698,0,216,54,293,0,108,3888,810,8310,8310⟩,618,324,324,68,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,8310⟩,0,0,0,0,0⟩,8310⟩
theorem valid4 : Checked c4 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨9,0,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,28⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,6,0,28,28⟩,4,0,0,1,0⟩,28⟩
theorem valid5 : Checked c5 7 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 7 10 10 2 3 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
end Cached8101.Cross.BlockBudget.T1010K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.T1010K7P2Q3.checked
