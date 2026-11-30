import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P1Q1
namespace Cached8101.Cross.BlockBudget.P17Typed9X9K6P1Q1
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨7,3,3,5⟩,⟨⟨497,245,294,49,203,0,98,2604,588,826,1218⟩,70,42,0,14,0⟩,⟨⟨426,210,252,42,174,0,84,2232,504,708,1044⟩,60,36,0,12,0⟩,0⟩
theorem valid0:TypeValid c0 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨9,3,3,3⟩,⟨⟨72,120,144,24,24,0,112,1152,96,144,480⟩,0,0,0,0,0⟩,⟨⟨27,45,54,9,9,0,42,432,36,54,180⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨9,3,3,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨59,45,54,9,17,0,26,432,84,102,210⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨9,3,3,5⟩,⟨⟨59,45,54,9,17,0,26,432,84,102,210⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨9,3,2,2⟩,⟨⟨0,0,1,0,0,0,0,8,0,6,6⟩,2,0,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨7,2,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨16,54,54,9,7,0,48,486,18,54,195⟩,9,0,0,3,0⟩,0⟩
theorem valid5:TypeValid c5 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨8,2,2,3⟩,⟨⟨0,3,0,0,0,0,0,18,0,7,7⟩,3,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid6:TypeValid c6 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨8,2,3,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,3,0,0,0,0,30,0,22,22⟩,8,2,3,1,0⟩,0⟩
theorem valid7:TypeValid c7 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨6,2,2,5⟩),(⟨0,0,2⟩,⟨6,2,3,4⟩),(⟨0,0,2⟩,⟨6,3,2,4⟩),(⟨0,0,2⟩,⟨6,3,3,3⟩),(⟨0,0,2⟩,⟨7,2,2,4⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked:TypesTable rest Square17T99K6P1Q1.leftOver 6 9 9 1 1 2 5 5:=by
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
end Cached8101.Cross.BlockBudget.P17Typed9X9K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P17Typed9X9K6P1Q1.checked
