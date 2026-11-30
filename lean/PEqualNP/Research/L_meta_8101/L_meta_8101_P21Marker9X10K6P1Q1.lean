import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K6P1Q1
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q1
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,5,3,6⟩,⟨⟨3,0,0,2,1,0,6,0,4,10,21⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 10 1 1 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨8,2,5,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨16,0,0,9,7,0,27,0,18,54,108⟩,9,0,0,3,0⟩,0⟩
theorem valid1:MarkerValid c1 6 9 10 1 1 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨8,2,4,3⟩,⟨⟨36,0,0,20,12,0,56,0,48,100,216⟩,0,0,0,0,0⟩,⟨⟨14,0,0,14,7,0,56,0,14,70,126⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 6 9 10 1 1 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨9,1,3,3⟩,⟨⟨8,0,0,7,2,0,23,0,12,35,75⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 6 9 10 1 1 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,1,1⟩,⟨8,2,5,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:MarkerTable rest P21Typed9X10K6P1Q1.rest 6 9 10 1 1 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q1.checked
