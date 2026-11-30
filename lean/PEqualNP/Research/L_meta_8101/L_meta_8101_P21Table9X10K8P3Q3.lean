import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A910K8P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨9,5,8,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,882⟩,0,0,0,0,0⟩,⟨⟨118,0,36,9,46,9,18,330,144,882,882⟩,21,0,0,0,0⟩,882⟩
theorem valid0 : Checked c0 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨12,2,2,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,206⟩,0,0,0,0,0⟩,⟨⟨26,0,12,0,9,6,0,72,34,206,206⟩,16,6,0,3,0⟩,206⟩
theorem valid1 : Checked c1 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨12,3,6,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,7210⟩,0,0,0,0,0⟩,⟨⟨558,0,164,41,230,0,82,2997,656,7210,7210⟩,487,251,251,62,0⟩,7210⟩
theorem valid2 : Checked c2 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨12,5,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1220⟩,0,0,0,0,0⟩,⟨⟨204,0,100,10,70,57,20,480,268,1220,1220⟩,26,0,60,0,13⟩,1220⟩
theorem valid3 : Checked c3 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨14,3,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,243⟩,0,0,0,0,0⟩,⟨⟨41,0,36,0,12,5,0,96,58,243,243⟩,15,0,12,0,3⟩,243⟩
theorem valid4 : Checked c4 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨14,1,3,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,831⟩,0,0,0,0,0⟩,⟨⟨13,0,10,1,5,1,2,312,16,831,831⟩,94,20,66,10,0⟩,831⟩
theorem valid5 : Checked c5 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨16,1,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,16⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,6,0,16,16⟩,2,0,3,0,0⟩,16⟩
theorem valid6 : Checked c6 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨13,1,1,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3358⟩,0,0,0,0,0⟩,⟨⟨826,0,612,6,214,48,12,1560,1224,3358,3358⟩,80,42,0,21,0⟩,3358⟩
theorem valid7 : Checked c7 8 9 10 4 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨14,0,0,2⟩]
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked : Table leftOver 8 9 10 3 3 0 4 5 16 := by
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
end Cached8101.Cross.BlockBudget.T21A910K8P3Q3
#print axioms Cached8101.Cross.BlockBudget.T21A910K8P3Q3.checked
