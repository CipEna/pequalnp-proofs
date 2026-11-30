import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P2Q3
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K7P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨7,2,5,3⟩,⟨⟨16,0,0,3,7,0,6,60,18,195,195⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 10 2 3 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨8,3,4,1⟩,⟨⟨16,0,0,3,7,0,6,60,18,195,195⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 10 2 3 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨8,1,4,3⟩,⟨⟨16,0,0,3,7,0,6,60,18,195,195⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 7 9 10 2 3 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨8,2,4,2⟩,⟨⟨16,0,0,3,7,0,6,60,18,195,195⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 7 9 10 2 3 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨7,2,6,1⟩),(⟨0,0,0⟩,⟨8,1,5,2⟩),(⟨0,0,0⟩,⟨8,2,5,1⟩),(⟨0,0,0⟩,⟨9,1,3,3⟩),(⟨0,0,0⟩,⟨9,1,4,2⟩),(⟨0,0,0⟩,⟨9,2,3,2⟩),(⟨0,0,0⟩,⟨9,2,4,1⟩),(⟨0,0,0⟩,⟨10,0,3,3⟩),(⟨0,0,0⟩,⟨10,0,4,2⟩),(⟨0,0,0⟩,⟨10,0,5,1⟩),(⟨0,0,0⟩,⟨10,1,3,2⟩),(⟨0,0,0⟩,⟨10,1,4,1⟩),(⟨0,0,0⟩,⟨11,0,3,2⟩),(⟨0,0,0⟩,⟨11,0,4,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:MarkerTable rest (T21A910K7P2Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 7 9 10 2 3 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P21Marker9X10K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K7P2Q3.checked
