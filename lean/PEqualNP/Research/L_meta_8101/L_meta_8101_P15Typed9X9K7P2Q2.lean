import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.P15Typed9X9K7P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,2,2,3⟩,⟨⟨102,0,36,9,48,3,18,2118,108,1737,1845⟩,646,246,162,123,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 9 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,2,2,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨102,0,36,9,48,3,18,2118,108,1737,1845⟩,646,246,162,123,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 9 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨8,2,2,2⟩),(⟨0,0,1⟩,⟨9,1,1,3⟩),(⟨0,0,1⟩,⟨9,1,2,2⟩),(⟨0,0,1⟩,⟨9,2,1,2⟩),(⟨0,0,1⟩,⟨9,2,2,1⟩),(⟨0,0,1⟩,⟨10,1,1,2⟩),(⟨0,0,1⟩,⟨10,1,2,1⟩),(⟨0,0,1⟩,⟨10,2,1,1⟩),(⟨0,0,1⟩,⟨11,1,1,1⟩),(⟨0,0,1⟩,⟨12,0,0,2⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Next99K7P2Q2.leftOver 7 9 9 2 2 1 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P15Typed9X9K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X9K7P2Q2.checked
