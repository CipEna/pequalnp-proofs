import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K8P1Q1
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨14,4,4,4⟩,⟨⟨2128,668,2016,288,652,0,744,14112,2952,3912,7368⟩,192,772,0,0,0⟩,⟨⟨1863,1174,2282,326,576,0,1098,15974,2574,3456,7368⟩,115,456,0,0,0⟩,7368⟩
theorem valid0 : Checked c0 8 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 9 1 1 4 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.Next99K8P1Q1
#print axioms Cached8101.Cross.BlockBudget.Next99K8P1Q1.checked
