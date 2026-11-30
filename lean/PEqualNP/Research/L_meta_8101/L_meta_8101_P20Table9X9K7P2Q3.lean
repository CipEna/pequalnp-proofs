import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K7P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,8,8,8⟩,⟨⟨58,0,36,6,22,9,12,195,72,468,468⟩,12,3,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,468⟩,0,0,0,0,0⟩,468⟩
theorem valid0 : Checked c0 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,10,10,10⟩,⟨⟨68,0,36,7,26,7,14,222,84,561,561⟩,16,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,561⟩,0,0,0,0,0⟩,561⟩
theorem valid1 : Checked c1 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨16,2,2,2⟩,⟨⟨0,0,0,0,0,0,0,3,0,7,7⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,7⟩,0,0,0,0,0⟩,7⟩
theorem valid2 : Checked c2 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨13,1,1,4⟩,⟨⟨0,0,0,0,0,0,0,3,0,7,7⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,7⟩,0,0,0,0,0⟩,7⟩
theorem valid3 : Checked c3 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨13,1,4,1⟩,⟨⟨24,0,20,4,6,0,12,150,36,310,310⟩,14,0,31,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,310⟩,0,0,0,0,0⟩,310⟩
theorem valid4 : Checked c4 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨13,4,2,2⟩,⟨⟨0,0,0,0,0,0,0,18,0,42,42⟩,6,2,2,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,42⟩,0,0,0,0,0⟩,42⟩
theorem valid5 : Checked c5 7 9 9 5 5 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5]
theorem checked : Table leftOver 7 9 9 2 3 0 5 5 16 := by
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
end Cached8101.Cross.BlockBudget.Square20T99K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.Square20T99K7P2Q3.checked
