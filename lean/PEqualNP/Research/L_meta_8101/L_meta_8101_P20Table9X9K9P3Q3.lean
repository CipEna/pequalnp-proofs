import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Square20T99K9P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def leftOver : List Caps := [⟨16,0,0,0⟩]
def tickets : List Cert := []
theorem checked : Table leftOver 9 9 9 3 3 1 5 5 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
end Cached8101.Cross.BlockBudget.Square20T99K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.Square20T99K9P3Q3.checked
