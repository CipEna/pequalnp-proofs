import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K8P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,4,8,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1716⟩,0,0,0,0,0⟩,⟨⟨268,0,138,18,88,26,36,807,360,1716,1716⟩,24,15,15,3,7⟩,1716⟩
theorem valid0 : Checked c0 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨7,4,12,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,400⟩,0,0,0,0,0⟩,⟨⟨72,0,6,3,42,0,3,130,72,400,400⟩,8,0,0,0,0⟩,400⟩
theorem valid1 : Checked c1 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨13,4,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,1716⟩,0,0,0,0,0⟩,⟨⟨268,0,138,18,88,26,36,807,360,1716,1716⟩,24,15,15,3,7⟩,1716⟩
theorem valid2 : Checked c2 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨16,2,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,36⟩,0,0,0,0,0⟩,⟨⟨4,0,3,0,1,1,0,15,6,36,36⟩,3,0,2,0,1⟩,36⟩
theorem valid3 : Checked c3 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3]
theorem checked : Table leftOver 8 9 11 3 3 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.T21A911K8P3Q3
#print axioms Cached8101.Cross.BlockBudget.T21A911K8P3Q3.checked
