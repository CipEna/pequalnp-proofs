import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A1010K9P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨13,4,4,4⟩,⟨⟨40848,8832,19872,3312,14352,2208,6624,132480,52992,59616,86112⟩,0,0,0,0,0⟩,⟨⟨17484,1630,7670,1510,7034,2325,3835,52644,20900,26496,86112⟩,1288,1104,0,230,0⟩,86112⟩
theorem valid0 : Checked c0 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨14,2,1,1⟩,⟨⟨4028,798,2052,342,1482,228,779,14364,5092,6726,9462⟩,532,228,0,114,0⟩,⟨⟨1688,0,1404,132,632,160,264,4584,2112,2736,9462⟩,180,0,256,0,0⟩,9462⟩
theorem valid1 : Checked c1 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨14,0,2,2⟩,⟨⟨1813,294,1176,147,637,0,294,5586,2352,2646,3822⟩,0,0,0,0,0⟩,⟨⟨154,180,276,30,46,108,138,1956,216,1176,3822⟩,700,0,0,250,0⟩,3822⟩
theorem valid2 : Checked c2 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨15,0,0,1⟩,⟨⟨104,390,546,78,0,0,468,4368,312,2106,2730⟩,1326,0,0,455,0⟩,⟨⟨200,48,336,24,56,0,72,1056,288,624,2730⟩,240,0,0,96,0⟩,2730⟩
theorem valid3 : Checked c3 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨15,0,1,0⟩,⟨⟨494,78,858,39,182,0,78,2028,624,1092,1560⟩,195,0,0,0,0⟩,⟨⟨0,0,252,36,0,0,324,972,0,468,1560⟩,324,0,0,126,0⟩,1560⟩
theorem valid4 : Checked c4 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨15,1,0,0⟩,⟨⟨0,12,42,6,0,0,54,222,0,102,150⟩,70,0,0,25,0⟩,⟨⟨16,0,48,0,8,0,0,48,16,48,150⟩,16,0,0,0,0⟩,150⟩
theorem valid5 : Checked c5 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨16,0,0,0⟩,⟨⟨0,12,42,6,0,0,54,222,0,78,150⟩,46,0,0,13,0⟩,⟨⟨0,0,72,0,0,0,0,72,0,72,150⟩,48,0,0,12,0⟩,150⟩
theorem valid6 : Checked c6 9 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6]
theorem checked : Table leftOver 9 10 10 2 3 2 4 4 16 := by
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
end Cached8101.Cross.BlockBudget.T21A1010K9P2Q3
#print axioms Cached8101.Cross.BlockBudget.T21A1010K9P2Q3.checked
