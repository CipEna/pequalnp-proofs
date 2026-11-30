import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X11K7P1Q3
namespace Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,1,4,2⟩,⟨⟨8,0,0,3,2,0,9,27,12,60,75⟩,9,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 11 1 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P21Typed9X11K7P1Q3.rest 7 9 11 1 3 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q3
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q3.checked
