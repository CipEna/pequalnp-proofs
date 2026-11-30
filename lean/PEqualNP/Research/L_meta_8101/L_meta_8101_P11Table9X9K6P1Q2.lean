import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T99K6P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨6,12,12,12⟩,⟨⟨29,15,18,3,11,0,6,144,36,42,66⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,66⟩,0,0,0,0,0⟩,66⟩
theorem valid0 : Checked c0 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨9,2,6,6⟩,⟨⟨655,605,726,121,208,0,428,6144,894,1248,2700⟩,56,42,28,0,0⟩,⟨⟨0,0,0,0,0,0,0,1734,0,1452,2700⟩,578,282,14,141,0⟩,2700⟩
theorem valid1 : Checked c1 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨13,3,3,3⟩,⟨⟨4,5,6,1,1,0,4,48,6,9,21⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,21⟩,0,0,0,0,0⟩,21⟩
theorem valid2 : Checked c2 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨9,6,3,3⟩,⟨⟨7508,4515,5418,903,2504,0,2082,59463,10008,23358,34194⟩,4383,1791,1791,466,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,34194⟩,0,0,0,0,0⟩,34194⟩
theorem valid3 : Checked c3 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3]
theorem checked : Table leftOver 6 9 9 1 2 1 4 4 13 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.T99K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.T99K6P1Q2.checked
