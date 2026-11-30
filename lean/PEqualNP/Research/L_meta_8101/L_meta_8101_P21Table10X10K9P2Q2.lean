import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A1010K9P2Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,4,2,2⟩,⟨⟨184,0,182,36,55,0,166,1092,258,330,900⟩,0,38,0,0,0⟩,⟨⟨375,90,210,35,125,0,85,1380,500,570,900⟩,0,0,0,0,0⟩,900⟩
theorem valid0 : Checked c0 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨16,2,2,2⟩,⟨⟨42,0,36,6,12,0,22,216,60,72,150⟩,0,12,0,0,0⟩,⟨⟨46,0,42,6,13,0,20,222,66,78,150⟩,0,12,0,0,0⟩,150⟩
theorem valid1 : Checked c1 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨11,4,4,3⟩,⟨⟨12,3,6,1,4,0,2,42,16,18,54⟩,0,0,0,0,0⟩,⟨⟨24,6,12,2,8,0,4,84,32,36,54⟩,0,0,0,0,0⟩,54⟩
theorem valid2 : Checked c2 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨13,1,4,2⟩,⟨⟨64,12,42,6,22,0,15,222,84,96,150⟩,0,0,0,0,0⟩,⟨⟨30,0,30,6,9,0,28,180,42,54,150⟩,0,6,0,0,0⟩,150⟩
theorem valid3 : Checked c3 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨12,0,1,3⟩,⟨⟨104,16,48,8,40,0,16,288,128,144,450⟩,0,0,0,0,0⟩,⟨⟨81,36,108,18,27,0,90,648,108,306,450⟩,135,0,0,54,0⟩,450⟩
theorem valid4 : Checked c4 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨12,1,0,3⟩,⟨⟨72,36,108,18,18,0,90,648,108,306,450⟩,144,0,0,63,0⟩,⟨⟨104,16,48,8,40,0,16,288,128,144,450⟩,0,0,0,0,0⟩,450⟩
theorem valid5 : Checked c5 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨12,0,0,4⟩,⟨13,0,0,3⟩]
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 9 10 10 2 2 3 4 4 16 := by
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
end Cached8101.Cross.BlockBudget.T21A1010K9P2Q2
#print axioms Cached8101.Cross.BlockBudget.T21A1010K9P2Q2.checked
