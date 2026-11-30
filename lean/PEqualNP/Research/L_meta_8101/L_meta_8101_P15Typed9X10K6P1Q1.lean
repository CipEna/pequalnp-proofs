import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K6P1Q1
namespace Cached8101.Cross.BlockBudget.P15Typed9X10K6P1Q1
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,4,4,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨39,25,30,5,11,0,16,270,56,66,126⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨7,4,3,5⟩,⟨⟨20,10,12,2,8,0,4,135,24,48,80⟩,10,3,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨8,4,4,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨3,5,6,1,1,0,5,54,4,6,25⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨7,4,4,3⟩,⟨⟨220,261,138,23,82,0,46,2235,276,492,837⟩,85,24,0,12,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨7,4,3,5⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨112,45,54,9,40,0,18,504,144,168,240⟩,3,3,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨8,2,2,3⟩,⟨⟨0,3,0,0,0,0,0,18,0,7,7⟩,3,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:TypeValid c5 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨7,2,3,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨32,108,108,18,14,0,99,1080,36,108,468⟩,18,0,0,6,0⟩,0⟩
theorem valid6:TypeValid c6 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨6,4,2,3⟩,⟨⟨6,26,24,4,3,0,22,228,6,26,90⟩,6,0,0,2,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid7:TypeValid c7 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c8:Cert:=⟨⟨8,1,3,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,104,108,18,0,0,108,1056,0,234,450⟩,120,0,0,45,0⟩,0⟩
theorem valid8:TypeValid c8 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c9:Cert:=⟨⟨8,4,4,5⟩,⟨⟨84,147,54,9,30,0,18,1503,108,555,690⟩,102,51,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid9:TypeValid c9 6 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨6,2,2,5⟩),(⟨0,0,2⟩,⟨6,3,2,4⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked:TypesTable rest Next910K6P1Q1.leftOver 6 9 10 1 1 2 4 4:=by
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
end Cached8101.Cross.BlockBudget.P15Typed9X10K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X10K6P1Q1.checked
