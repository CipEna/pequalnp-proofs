import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Eleven911K6P2Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨7,9,15,9⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,30⟩,0,0,0,0,0⟩,⟨⟨9,5,6,1,3,0,2,60,12,14,30⟩,0,0,0,0,0⟩,30⟩
theorem valid0 : Checked c0 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨11,3,7,7⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,2826⟩,0,0,0,0,0⟩,⟨⟨495,390,354,59,159,0,130,5562,672,2028,2826⟩,440,132,132,44,0⟩,2826⟩
theorem valid1 : Checked c1 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨11,7,3,3⟩,⟨⟨0,0,0,0,0,0,0,1710,0,1512,2694⟩,402,198,174,32,0⟩,⟨⟨639,355,708,71,213,0,142,5670,852,1182,2694⟩,94,0,0,0,47⟩,2694⟩
theorem valid2 : Checked c2 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,60⟩,0,0,0,0,0⟩,⟨⟨0,5,23,1,0,0,6,145,0,44,60⟩,10,0,0,0,5⟩,60⟩
theorem valid3 : Checked c3 6 9 11 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3]
theorem checked : Table leftOver 6 9 11 2 1 1 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.Eleven911K6P2Q1
#print axioms Cached8101.Cross.BlockBudget.Eleven911K6P2Q1.checked
