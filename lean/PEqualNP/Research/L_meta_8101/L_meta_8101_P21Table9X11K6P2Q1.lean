import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K6P2Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,12,16,12⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,⟨⟨12,5,6,1,4,0,2,60,16,18,30⟩,0,0,0,0,0⟩,30⟩
theorem valid0 : Checked c0 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,3,8,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6927⟩,0,0,0,0,0⟩,⟨⟨1440,504,1285,126,468,0,270,13398,1944,5247,6927⟩,1119,359,359,35,0⟩,6927⟩
theorem valid1 : Checked c1 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨16,4,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,50⟩,0,0,0,0,0⟩,⟨⟨0,5,30,1,0,0,6,180,0,30,50⟩,5,0,0,0,5⟩,50⟩
theorem valid2 : Checked c2 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨10,8,2,2⟩,⟨⟨0,0,0,0,0,0,0,342,0,312,624⟩,114,30,54,15,0⟩,⟨⟨156,65,156,13,52,0,26,1170,208,312,624⟩,39,0,0,0,0⟩,624⟩
theorem valid3 : Checked c3 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨10,2,2,8⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,27⟩,0,0,0,0,0⟩,⟨⟨0,6,0,0,0,0,0,54,0,27,27⟩,11,3,0,3,0⟩,27⟩
theorem valid4 : Checked c4 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨11,5,1,4⟩,⟨⟨0,0,0,0,0,0,0,36,0,24,155⟩,12,6,0,3,0⟩,⟨⟨12,5,101,1,4,0,2,565,16,131,155⟩,25,0,6,0,1⟩,155⟩
theorem valid5 : Checked c5 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨10,5,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,75⟩,0,0,0,0,0⟩,⟨⟨0,0,20,0,0,0,0,115,0,75,75⟩,15,0,3,0,3⟩,75⟩
theorem valid6 : Checked c6 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨9,1,3,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,8⟩,0,0,0,0,0⟩,⟨⟨0,3,0,0,0,0,0,18,0,8,8⟩,4,0,0,1,0⟩,8⟩
theorem valid7 : Checked c7 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c8 : Cert := ⟨⟨9,3,2,5⟩,⟨⟨0,0,0,0,0,0,0,288,0,240,840⟩,96,48,0,24,0⟩,⟨⟨240,115,120,20,80,0,40,1620,320,600,840⟩,100,30,30,10,0⟩,840⟩
theorem valid8 : Checked c8 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c9 : Cert := ⟨⟨11,2,2,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,28⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,33,0,28,28⟩,10,3,3,1,0⟩,28⟩
theorem valid9 : Checked c9 6 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked : Table leftOver 6 9 11 2 1 1 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
end Cached8101.Cross.BlockBudget.T21A911K6P2Q1
#print axioms Cached8101.Cross.BlockBudget.T21A911K6P2Q1.checked
