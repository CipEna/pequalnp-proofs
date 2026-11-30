import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K9P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,0,8,0⟩,⟨⟨190,38,0,19,76,0,38,570,228,266,420⟩,0,0,0,0,0⟩,⟨⟨28,0,70,14,14,0,0,420,714,154,420⟩,70,0,0,21,0⟩,420⟩
theorem valid0 : Checked c0 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨12,0,4,0⟩,⟨⟨190,38,0,19,76,0,38,570,228,266,420⟩,0,0,0,0,0⟩,⟨⟨98,0,70,14,35,0,0,420,924,154,420⟩,0,0,0,0,0⟩,420⟩
theorem valid1 : Checked c1 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨16,0,0,0⟩,⟨⟨0,70,0,30,0,0,240,960,0,300,660⟩,170,0,0,50,0⟩,⟨⟨0,0,191,22,0,0,0,822,990,360,660⟩,218,0,0,60,0⟩,660⟩
theorem valid2 : Checked c2 9 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := [⟨13,0,3,0⟩,⟨14,0,2,0⟩,⟨15,0,1,0⟩]
def tickets : List Cert := [c0,c1,c2]
theorem checked : Table leftOver 9 9 11 2 3 2 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
end Cached8101.Cross.BlockBudget.T21A911K9P2Q3
#print axioms Cached8101.Cross.BlockBudget.T21A911K9P2Q3.checked
