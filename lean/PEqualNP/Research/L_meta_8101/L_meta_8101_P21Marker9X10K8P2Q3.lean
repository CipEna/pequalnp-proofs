import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K8P2Q3
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,0,2,2⟩,⟨⟨10,2,8,2,3,0,5,48,14,18,42⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 8 9 10 2 3 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨12,0,3,1⟩),(⟨0,0,1⟩,⟨13,0,2,1⟩)]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P21Typed9X10K8P2Q3.rest 8 9 10 2 3 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q3.checked
