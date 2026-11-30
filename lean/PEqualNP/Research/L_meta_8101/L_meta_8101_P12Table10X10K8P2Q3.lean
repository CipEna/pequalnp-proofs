import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K8P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨8,6,6,5⟩,⟨⟨166,30,78,14,61,14,28,516,210,238,350⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,350⟩,0,0,0,0,0⟩,350⟩
theorem valid0 : Checked c0 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,6,3,3⟩,⟨⟨1382,132,579,114,527,0,228,6222,1710,3000,4287⟩,531,363,363,39,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,4287⟩,0,0,0,0,0⟩,4287⟩
theorem valid1 : Checked c1 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨11,2,2,6⟩,⟨⟨624,48,240,48,264,48,96,2520,720,1536,1920⟩,360,168,84,84,42⟩,⟨⟨70,0,0,0,35,0,0,336,70,294,1920⟩,112,42,0,21,0⟩,1920⟩
theorem valid2 : Checked c2 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨11,2,6,3⟩,⟨⟨141750,28350,68850,12150,50625,8100,24300,461700,182250,206550,303750⟩,0,0,0,0,0⟩,⟨⟨18532,0,6102,1356,8362,0,2712,134664,20340,97200,303750⟩,33588,13056,9006,6528,0⟩,303750⟩
theorem valid3 : Checked c3 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨13,1,1,3⟩,⟨⟨672,0,192,48,312,0,96,5094,720,3180,3750⟩,1314,528,243,264,0⟩,⟨⟨0,0,0,0,0,0,0,570,0,570,3750⟩,190,0,285,0,0⟩,3750⟩
theorem valid4 : Checked c4 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨13,3,1,1⟩,⟨⟨96,0,48,12,45,0,50,936,102,552,696⟩,234,84,84,51,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,696⟩,0,0,0,0,0⟩,696⟩
theorem valid5 : Checked c5 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨15,1,1,1⟩,⟨⟨0,0,0,0,0,0,0,6,0,6,6⟩,2,0,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid6 : Checked c6 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨12,0,3,1⟩,⟨⟨68,0,66,6,23,0,12,264,90,138,210⟩,18,6,6,0,0⟩,⟨⟨0,12,0,0,0,0,0,96,0,72,210⟩,52,0,0,16,0⟩,210⟩
theorem valid7 : Checked c7 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c8 : Cert := ⟨⟨12,1,2,0⟩,⟨⟨0,0,3,0,0,0,0,6,0,6,6⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid8 : Checked c8 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c9 : Cert := ⟨⟨13,0,2,0⟩,⟨⟨0,0,3,0,0,0,0,6,0,6,6⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid9 : Checked c9 8 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked : Table leftOver 8 10 10 2 3 1 3 3 15 := by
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
end Cached8101.Cross.BlockBudget.T1010K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.T1010K8P2Q3.checked
