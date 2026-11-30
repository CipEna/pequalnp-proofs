import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K7P1Q2
namespace Cached8101.Cross.BlockBudget.P15Typed9X10K7P1Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,1,3,2⟩,⟨⟨13,18,21,3,4,0,12,168,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨9,1,3,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨31,2,14,3,13,0,9,189,36,104,133⟩,35,16,7,8,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨10,1,3,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,99,0,87,87⟩,33,6,19,3,0⟩,0⟩
theorem valid2:TypeValid c2 7 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,1⟩,⟨10,1,2,2⟩)]
def cs:List Cert:=[c0,c1,c2]
theorem checked:TypesTable rest Next910K7P1Q2.leftOver 7 9 10 1 2 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
end Cached8101.Cross.BlockBudget.P15Typed9X10K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X10K7P1Q2.checked
