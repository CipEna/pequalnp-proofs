import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K7P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,6,12,6⟩,⟨⟨29,18,21,3,11,0,6,168,36,42,66⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,66⟩,0,0,0,0,0⟩,66⟩
theorem valid0 : Checked c0 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,6,3,6⟩,⟨⟨0,23,0,0,0,0,0,242,0,141,141⟩,42,9,9,9,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,141⟩,0,0,0,0,0⟩,141⟩
theorem valid1 : Checked c1 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,27,0,20,20⟩,5,3,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,20⟩,0,0,0,0,0⟩,20⟩
theorem valid2 : Checked c2 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨9,1,5,3⟩,⟨⟨9,8,7,1,3,0,2,76,12,18,30⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,30⟩
theorem valid3 : Checked c3 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨9,1,7,1⟩,⟨⟨882,588,2044,98,294,0,196,8218,1176,2058,2940⟩,196,0,7,0,189⟩,⟨⟨0,0,0,0,0,0,0,918,0,882,2940⟩,306,18,198,9,0⟩,2940⟩
theorem valid4 : Checked c4 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨9,3,5,1⟩,⟨⟨27,18,21,3,9,0,6,190,36,54,90⟩,6,1,7,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,90⟩,0,0,0,0,0⟩,90⟩
theorem valid5 : Checked c5 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨11,1,5,1⟩,⟨⟨0,0,8,0,0,0,0,18,0,10,10⟩,2,0,1,0,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,10⟩,0,0,0,0,0⟩,10⟩
theorem valid6 : Checked c6 7 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6]
theorem checked : Table leftOver 7 9 11 1 3 1 3 3 15 := by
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
end Cached8101.Cross.BlockBudget.Eleven911K7P1Q3
#print axioms Cached8101.Cross.BlockBudget.Eleven911K7P1Q3.checked
