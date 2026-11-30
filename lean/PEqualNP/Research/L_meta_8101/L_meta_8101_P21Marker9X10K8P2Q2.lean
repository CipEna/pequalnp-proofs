import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K8P2Q2
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨13,2,0,3⟩,⟨⟨0,12,0,6,0,0,0,150,0,42,114⟩,22,0,0,7,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 8 9 10 2 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,0,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,6,0,2,0,0,0,60,0,26,42⟩,18,0,0,7,0⟩,0⟩
theorem valid1:MarkerValid c1 8 9 10 2 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,1,1⟩,⟨13,0,2,1⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:MarkerTable rest P21Typed9X10K8P2Q2.rest 8 9 10 2 2 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K8P2Q2.checked
