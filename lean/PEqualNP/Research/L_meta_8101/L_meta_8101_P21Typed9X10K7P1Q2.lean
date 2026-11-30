import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P1Q2
namespace Cached8101.Cross.BlockBudget.P21Typed9X10K7P1Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,3,4,4⟩,⟨⟨13,18,21,3,4,0,12,168,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,3,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨254,0,88,19,102,0,38,1329,304,807,1111⟩,200,106,105,23,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨11,0,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,6,0,0,0,0,0,42,0,30,30⟩,22,0,0,7,0⟩,0⟩
theorem valid2:TypeValid c2 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨12,0,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,24,18,6,0,0,42,294,0,114,186⟩,70,0,20,19,0⟩,0⟩
theorem valid3:TypeValid c3 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨9,3,3,1⟩,⟨⟨45,54,63,9,15,0,34,504,60,78,180⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨10,0,2,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,6,0,0,0,0,0,42,0,30,30⟩,22,0,0,7,0⟩,0⟩
theorem valid5:TypeValid c5 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨10,1,4,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨123,0,72,18,57,0,82,1125,132,627,843⟩,258,87,93,57,0⟩,0⟩
theorem valid6:TypeValid c6 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨9,1,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨44,0,16,4,20,0,12,294,48,173,210⟩,66,30,12,15,0⟩,0⟩
theorem valid7:TypeValid c7 7 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,1⟩,⟨9,1,3,3⟩),(⟨1,0,1⟩,⟨9,2,3,2⟩),(⟨1,0,1⟩,⟨9,2,4,1⟩),(⟨1,0,1⟩,⟨10,1,2,3⟩),(⟨1,0,1⟩,⟨10,1,3,2⟩),(⟨1,0,1⟩,⟨10,2,2,2⟩),(⟨1,0,1⟩,⟨10,2,3,1⟩),(⟨1,0,1⟩,⟨10,2,4,0⟩),(⟨1,0,1⟩,⟨11,1,2,2⟩),(⟨1,0,1⟩,⟨11,1,3,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked:TypesTable rest T21A910K7P1Q2.leftOver 7 9 10 1 2 2 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
end Cached8101.Cross.BlockBudget.P21Typed9X10K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P21Typed9X10K7P1Q2.checked
