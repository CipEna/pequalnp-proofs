import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K7P1Q2
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K7P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,2,4,3⟩,⟨⟨8,0,0,2,3,0,5,0,10,14,30⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨11,1,2,2⟩,⟨⟨16,0,0,9,7,0,36,0,18,63,144⟩,12,0,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,1⟩,⟨10,2,4,0⟩),(⟨1,0,1⟩,⟨11,1,3,1⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:MarkerTable rest P21Typed9X10K7P1Q2.rest 7 9 10 1 2 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P21Marker9X10K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K7P1Q2.checked
