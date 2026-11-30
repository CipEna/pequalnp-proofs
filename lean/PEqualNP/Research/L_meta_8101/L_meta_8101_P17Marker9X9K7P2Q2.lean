import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Typed9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.P17Marker9X9K7P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨9,4,4,4⟩,⟨⟨64,24,0,12,28,0,24,240,72,96,192⟩,0,0,0,0,0⟩,⟨⟨80,30,0,15,35,0,30,300,90,120,240⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨10,1,3,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨2,0,0,3,1,0,16,60,2,21,48⟩,8,6,0,3,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨9,3,1,2⟩,⟨⟨8,0,0,3,4,0,10,60,8,27,51⟩,8,6,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨10,1,1,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨2,0,0,3,1,0,16,60,2,21,48⟩,8,6,0,3,0⟩,0⟩
theorem valid3:MarkerValid c3 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨10,2,1,2⟩,⟨⟨2,0,0,3,1,0,16,60,2,21,48⟩,8,6,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:MarkerValid c4 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨10,3,1,1⟩,⟨⟨27,5,10,8,11,0,16,243,32,116,188⟩,39,20,9,10,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:MarkerValid c5 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨12,0,0,3⟩,⟨⟨0,6,0,3,0,0,0,60,0,18,42⟩,10,0,0,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid6:MarkerValid c6 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨12,0,1,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,6,0,3,0,0,0,60,0,18,42⟩,10,0,0,4,0⟩,0⟩
theorem valid7:MarkerValid c7 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c8:Cert:=⟨⟨12,1,0,2⟩,⟨⟨0,6,0,3,0,0,0,60,0,18,42⟩,10,0,0,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid8:MarkerValid c8 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c9:Cert:=⟨⟨13,0,0,2⟩,⟨⟨0,5,0,2,0,0,0,45,0,12,30⟩,6,0,0,2,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid9:MarkerValid c9 7 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨9,2,2,2⟩),(⟨0,0,1⟩,⟨9,2,3,1⟩),(⟨0,0,1⟩,⟨9,3,2,1⟩),(⟨0,0,1⟩,⟨9,3,3,0⟩),(⟨0,0,1⟩,⟨10,2,2,1⟩),(⟨0,0,1⟩,⟨10,2,3,0⟩),(⟨0,0,1⟩,⟨10,3,2,0⟩),(⟨0,0,1⟩,⟨11,1,1,2⟩),(⟨0,0,1⟩,⟨11,1,2,1⟩),(⟨0,0,1⟩,⟨11,2,1,1⟩),(⟨0,0,1⟩,⟨11,2,2,0⟩),(⟨0,0,1⟩,⟨12,1,1,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked:MarkerTable rest P17Typed9X9K7P2Q2.rest 7 9 9 2 2 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
end Cached8101.Cross.BlockBudget.P17Marker9X9K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P17Marker9X9K7P2Q2.checked
