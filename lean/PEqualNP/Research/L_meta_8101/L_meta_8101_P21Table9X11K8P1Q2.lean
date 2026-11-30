import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K8P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,4,12,4⟩,⟨⟨8892,14364,16416,2052,2736,0,8208,131328,12312,16416,41724⟩,0,0,0,0,0⟩,⟨⟨15540,0,10004,1332,4218,798,3663,58212,22644,25308,41724⟩,0,1644,0,0,0⟩,41724⟩
theorem valid0 : Checked c0 8 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 8 9 11 1 2 3 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K8P1Q2
#print axioms Cached8101.Cross.BlockBudget.T21A911K8P1Q2.checked
