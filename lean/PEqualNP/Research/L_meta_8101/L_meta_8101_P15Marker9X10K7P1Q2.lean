import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X10K7P1Q2
namespace Cached8101.Cross.BlockBudget.P15Marker9X10K7P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,1,2,2⟩,⟨⟨6,0,0,3,3,0,12,0,6,18,43⟩,3,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 10 1 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P15Typed9X10K7P1Q2.rest 7 9 10 1 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P15Marker9X10K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X10K7P1Q2.checked
