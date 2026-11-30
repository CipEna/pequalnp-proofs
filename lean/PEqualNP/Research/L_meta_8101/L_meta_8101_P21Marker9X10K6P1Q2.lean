import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K6P1Q2
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,2,6,5⟩,⟨⟨21,0,0,7,9,0,16,0,24,38,80⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨8,5,5,2⟩,⟨⟨21,0,0,7,9,0,16,40,24,115,120⟩,16,0,8,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨5,4,7,4⟩,⟨⟨340,0,0,85,170,0,170,216,340,605,1092⟩,36,0,60,0,0⟩,⟨⟨280,0,0,70,140,0,140,1450,280,1400,1400⟩,210,50,130,0,20⟩,0⟩
theorem valid2:MarkerValid c2 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨7,6,4,3⟩,⟨⟨6,0,0,3,3,0,9,9,6,30,36⟩,3,0,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨9,0,5,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,9,0,6,0,0,0,84,0,30,66⟩,17,0,0,8,0⟩,0⟩
theorem valid4:MarkerValid c4 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨10,1,3,3⟩,⟨⟨8,0,0,7,2,0,23,0,12,35,75⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:MarkerValid c5 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨8,0,6,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,9,0,6,0,0,0,84,0,30,66⟩,17,0,0,8,0⟩,0⟩
theorem valid6:MarkerValid c6 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨9,0,3,4⟩,⟨⟨8,0,0,7,2,0,23,0,12,35,75⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid7:MarkerValid c7 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c8:Cert:=⟨⟨5,5,6,2⟩,⟨⟨12,0,0,3,6,0,6,27,12,35,44⟩,4,1,7,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid8:MarkerValid c8 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c9:Cert:=⟨⟨6,3,4,4⟩,⟨⟨11,0,0,3,5,0,6,18,12,45,48⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid9:MarkerValid c9 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c10:Cert:=⟨⟨6,4,6,2⟩,⟨⟨22,0,0,6,10,0,12,63,24,90,96⟩,12,3,15,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid10:MarkerValid c10 6 9 10 1 2 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨8,1,5,2⟩),(⟨0,0,1⟩,⟨8,2,5,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10]
theorem checked:MarkerTable rest P21Typed9X10K6P1Q2.rest 6 9 10 1 2 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact valid10
end Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K6P1Q2.checked
