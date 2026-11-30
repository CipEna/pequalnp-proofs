import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K6P1Q1
namespace Cached8101.Cross.BlockBudget.P15Typed9X9K6P1Q1
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨6,2,2,4⟩,⟨⟨24,76,12,2,12,0,4,492,24,212,236⟩,92,0,0,35,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 6 9 9 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨6,2,2,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨24,76,12,2,12,0,4,492,24,212,236⟩,92,0,0,35,0⟩,0⟩
theorem valid1:TypeValid c1 6 9 9 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨6,2,2,4⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Next99K6P1Q1.leftOver 6 9 9 1 1 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P15Typed9X9K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X9K6P1Q1.checked
