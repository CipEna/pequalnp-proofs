import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X10K6P1Q2
namespace Cached8101.Cross.BlockBudget.P15Marker9X10K6P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨7,5,5,3⟩,⟨⟨59,0,0,17,27,0,36,168,64,245,264⟩,32,8,40,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 10 1 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨9,1,5,4⟩,⟨⟨9,0,0,5,3,0,14,0,12,25,54⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 6 9 10 1 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1]
theorem checked:MarkerTable rest P15Typed9X10K6P1Q2.rest 6 9 10 1 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P15Marker9X10K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X10K6P1Q2.checked
