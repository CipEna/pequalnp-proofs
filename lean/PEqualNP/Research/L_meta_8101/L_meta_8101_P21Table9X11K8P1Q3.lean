import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K8P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,4,8,4⟩,⟨⟨10213,7377,8448,1056,3877,0,2112,67584,12672,14814,23262⟩,15,15,0,0,0⟩,⟨⟨4491,0,1872,285,1641,270,570,15372,5700,8448,23262⟩,1089,1056,0,255,0⟩,23262⟩
theorem valid0 : Checked c0 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,4,12,4⟩,⟨⟨1116,465,651,93,558,0,186,4557,1116,1302,2046⟩,0,0,0,0,0⟩,⟨⟨576,11,120,24,336,0,24,1408,576,744,2046⟩,108,93,0,0,0⟩,2046⟩
theorem valid1 : Checked c1 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨16,2,2,2⟩,⟨⟨0,3,0,0,0,0,0,24,0,3,3⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3⟩,0,0,0,0,0⟩,3⟩
theorem valid2 : Checked c2 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨13,1,1,4⟩,⟨⟨0,3,0,0,0,0,0,24,0,14,14⟩,6,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,14⟩,0,0,0,0,0⟩,14⟩
theorem valid3 : Checked c3 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨13,1,4,1⟩,⟨⟨4545,6363,7272,909,1515,0,3434,58176,6060,7878,18180⟩,0,0,0,0,0⟩,⟨⟨3388,0,2772,308,1232,34,1078,19098,4312,10302,18180⟩,2978,1164,34,582,0⟩,18180⟩
theorem valid4 : Checked c4 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨13,4,2,2⟩,⟨⟨0,3,0,0,0,0,0,24,0,3,3⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,3⟩,0,0,0,0,0⟩,3⟩
theorem valid5 : Checked c5 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 8 9 11 1 3 2 4 4 16 := by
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
end Cached8101.Cross.BlockBudget.T21A911K8P1Q3
#print axioms Cached8101.Cross.BlockBudget.T21A911K8P1Q3.checked
