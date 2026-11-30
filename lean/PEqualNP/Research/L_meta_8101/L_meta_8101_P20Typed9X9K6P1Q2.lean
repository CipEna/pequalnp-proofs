import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Table9X9K6P1Q2
namespace Cached8101.Cross.BlockBudget.P20Typed9X9K6P1Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨11,3,4,4⟩,⟨⟨125,95,114,19,35,0,54,912,180,222,450⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨11,1,4,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,12,0,8,8⟩,4,2,0,1,0⟩,0⟩
theorem valid1:TypeValid c1 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨8,1,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,12,0,8,8⟩,4,2,0,1,0⟩,0⟩
theorem valid2:TypeValid c2 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨8,2,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,9,0,9,9⟩,3,0,2,0,0⟩,0⟩
theorem valid3:TypeValid c3 6 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,0⟩,⟨8,2,3,3⟩),(⟨1,0,0⟩,⟨8,3,3,2⟩),(⟨1,0,0⟩,⟨8,3,4,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:TypesTable rest Square20T99K6P1Q2.leftOver 6 9 9 1 2 1 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P20Typed9X9K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.P20Typed9X9K6P1Q2.checked
