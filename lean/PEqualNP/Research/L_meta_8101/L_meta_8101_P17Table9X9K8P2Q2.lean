import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square17T99K8P2Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨9,5,5,4⟩,⟨⟨116,28,64,12,44,12,24,384,144,168,462⟩,0,0,0,0,0⟩,⟨⟨203,49,112,21,77,21,42,672,252,294,462⟩,0,0,0,0,0⟩,462⟩
theorem valid0 : Checked c0 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨12,2,5,2⟩,⟨⟨17922,4128,9888,1854,6798,2151,3708,59328,22248,26352,43040⟩,198,0,990,0,198⟩,⟨⟨8397,2086,10483,2086,2799,0,9004,54678,11196,16688,43040⟩,660,495,0,165,0⟩,43040⟩
theorem valid1 : Checked c1 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨12,5,2,2⟩,⟨⟨8397,2086,10483,2086,2799,0,9004,54678,11196,16688,43040⟩,660,495,0,165,0⟩,⟨⟨17922,4128,9888,1854,6798,2151,3708,59328,22248,26352,43040⟩,198,0,990,0,198⟩,43040⟩
theorem valid2 : Checked c2 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨11,1,1,4⟩,⟨⟨30,3,21,3,12,0,6,96,36,49,98⟩,4,3,0,1,0⟩,⟨⟨30,3,21,3,12,0,6,96,36,49,98⟩,4,3,0,1,0⟩,98⟩
theorem valid3 : Checked c3 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨15,1,1,1⟩,⟨⟨4428,984,5412,984,1476,0,3936,32472,5904,11316,23124⟩,1968,1476,0,492,0⟩,⟨⟨4267,0,5398,943,1438,0,3772,32388,5658,11808,23124⟩,2450,2569,0,636,0⟩,23124⟩
theorem valid4 : Checked c4 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨12,2,2,2⟩,⟨⟨166,54,168,24,49,0,66,798,234,282,564⟩,0,0,0,0,0⟩,⟨⟨166,54,168,24,49,0,66,798,234,282,564⟩,0,0,0,0,0⟩,564⟩
theorem valid5 : Checked c5 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨10,2,2,5⟩,⟨⟨203,49,112,21,77,21,42,672,252,294,462⟩,0,0,0,0,0⟩,⟨⟨116,28,64,12,44,12,24,384,144,168,462⟩,0,0,0,0,0⟩,462⟩
theorem valid6 : Checked c6 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨13,0,2,2⟩,⟨⟨81,3,114,15,24,0,52,414,114,144,324⟩,0,12,0,0,0⟩,⟨⟨48,36,108,12,12,24,48,468,72,180,324⟩,60,0,0,18,0⟩,324⟩
theorem valid7 : Checked c7 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c8 : Cert := ⟨⟨13,2,1,1⟩,⟨⟨1209,225,1494,261,405,0,1030,8964,1608,3240,6372⟩,636,486,0,162,0⟩,⟨⟨1818,522,2088,270,522,0,756,8748,2592,3132,6372⟩,0,0,0,0,0⟩,6372⟩
theorem valid8 : Checked c8 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c9 : Cert := ⟨⟨12,0,0,3⟩,⟨⟨36,18,72,6,9,0,18,252,54,108,180⟩,30,0,0,9,0⟩,⟨⟨24,12,48,4,6,0,12,168,36,72,180⟩,20,0,0,6,0⟩,180⟩
theorem valid9 : Checked c9 8 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked : Table leftOver 8 9 9 2 2 2 5 5 15 := by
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
end Cached8101.Cross.BlockBudget.Square17T99K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.Square17T99K8P2Q2.checked
