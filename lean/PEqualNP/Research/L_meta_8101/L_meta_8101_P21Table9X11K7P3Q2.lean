import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T21A911K7P3Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,8,16,8⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,48822⟩,0,0,0,0,0⟩,⟨⟨5984,0,2889,450,1792,290,1054,27720,8384,48822,48822⟩,2160,1296,1296,108,0⟩,48822⟩
theorem valid0 : Checked c0 7 9 11 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 7 9 11 3 2 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.T21A911K7P3Q2
#print axioms Cached8101.Cross.BlockBudget.T21A911K7P3Q2.checked
