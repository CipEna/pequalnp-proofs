import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K6P1Q3
namespace Cached8101.Cross.BlockBudget.P16Marker9X11K6P1Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨6,0,6,3⟩,⟨⟨11,0,0,3,5,0,6,0,12,123,123⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 11 1 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest (Eleven911K6P1Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 6 9 11 1 3 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P16Marker9X11K6P1Q3
#print axioms Cached8101.Cross.BlockBudget.P16Marker9X11K6P1Q3.checked
