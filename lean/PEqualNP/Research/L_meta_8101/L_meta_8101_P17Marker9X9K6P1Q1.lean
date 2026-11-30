import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Typed9X9K6P1Q1
namespace Cached8101.Cross.BlockBudget.P17Marker9X9K6P1Q1
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨7,3,3,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨5,0,0,2,2,0,5,0,6,10,22⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 9 1 1 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P17Typed9X9K6P1Q1.rest 6 9 9 1 1 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P17Marker9X9K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P17Marker9X9K6P1Q1.checked
