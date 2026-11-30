import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K9P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,0,4,0⟩,⟨⟨120,24,0,12,48,0,24,360,144,168,630⟩,0,0,0,0,0⟩,⟨⟨210,63,42,21,98,0,0,882,1575,462,630⟩,126,0,0,28,0⟩,630⟩
theorem valid0 : Checked c0 9 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨16,0,1,0⟩,⟨⟨816,0,0,72,384,0,144,4032,864,2520,15942⟩,864,432,0,216,0⟩,⟨⟨4725,630,10272,315,493,2753,0,19722,28350,13422,15942⟩,4328,0,0,2164,0⟩,15942⟩
theorem valid1 : Checked c1 9 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨14,0,2,0⟩,⟨⟨544,0,0,48,256,0,96,1824,576,1248,3900⟩,288,0,0,0,0⟩,⟨⟨988,273,312,156,494,0,0,5382,9984,2652,3900⟩,923,0,0,247,0⟩,3900⟩
theorem valid2 : Checked c2 9 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2]
theorem checked : Table leftOver 9 9 10 3 3 1 4 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
end Cached8101.Cross.BlockBudget.T21A910K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.T21A910K9P3Q3.checked
