import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K9P2Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨5810,0,3486,498,2075,0,996,24402,7470,10458,15438⟩,996,1992,0,0,0⟩,⟨⟨2890,0,1875,438,1153,423,1908,11895,3474,4980,15438⟩,315,0,1260,0,315⟩,15438⟩
theorem valid0 : Checked c0 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 10 10 2 3 2 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T1010K9P2Q3
#print axioms Cached8101.Cross.BlockBudget.T1010K9P2Q3.checked
