import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed10X10K9P2Q2
namespace Cached8101.Cross.BlockBudget.P21Marker10X10K9P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨13,0,0,4⟩,⟨⟨0,5,0,4,0,0,0,105,0,32,80⟩,18,0,0,6,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 9 10 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P21Typed10X10K9P2Q2.rest 9 10 10 2 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P21Marker10X10K9P2Q2
#print axioms Cached8101.Cross.BlockBudget.P21Marker10X10K9P2Q2.checked
