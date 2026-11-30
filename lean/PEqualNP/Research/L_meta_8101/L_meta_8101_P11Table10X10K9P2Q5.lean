import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K9P2Q5
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨15,3,3,3⟩,⟨⟨727,0,224,56,307,0,112,3879,840,10146,10146⟩,605,319,319,68,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,10146⟩,0,0,0,0,0⟩,10146⟩
theorem valid0 : Checked c0 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 9 10 10 2 5 0 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T1010K9P2Q5
#print axioms Cached8101.Cross.BlockBudget.T1010K9P2Q5.checked
