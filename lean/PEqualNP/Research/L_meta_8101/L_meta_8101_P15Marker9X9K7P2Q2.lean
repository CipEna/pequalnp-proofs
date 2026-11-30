import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Typed9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.P15Marker9X9K7P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨9,2,2,3⟩,⟨⟨20,6,0,5,9,0,14,84,22,32,72⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨10,1,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨2,0,0,3,1,0,16,60,2,21,48⟩,8,6,0,3,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨10,2,1,1⟩,⟨⟨21,3,6,6,9,0,12,189,24,94,148⟩,33,16,11,8,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 7 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨12,0,0,2⟩,⟨⟨0,6,0,3,0,0,0,60,0,18,42⟩,10,0,0,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 7 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨9,2,2,1⟩),(⟨0,0,1⟩,⟨11,1,1,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:MarkerTable rest P15Typed9X9K7P2Q2.rest 7 9 9 2 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P15Marker9X9K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X9K7P2Q2.checked
