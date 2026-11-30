import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K7P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,8,8,8⟩,⟨⟨100436,117192,136724,19532,32138,0,71660,1150597,136596,186480,417690⟩,5410,8115,0,0,0⟩,⟨⟨119040,0,105885,15540,37500,15225,38880,522570,163080,231210,417690⟩,17490,31080,0,5830,0⟩,417690⟩
theorem valid0 : Checked c0 7 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 9 1 2 2 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.Next99K7P1Q2.checked
