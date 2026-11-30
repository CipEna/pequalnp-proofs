import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,12,12,12⟩,⟨⟨84,0,47,9,30,0,18,432,108,792,792⟩,45,21,21,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,792⟩,0,0,0,0,0⟩,792⟩
theorem valid0 : Checked c0 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 9 9 1 3 0 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.Next99K6P1Q3.checked
