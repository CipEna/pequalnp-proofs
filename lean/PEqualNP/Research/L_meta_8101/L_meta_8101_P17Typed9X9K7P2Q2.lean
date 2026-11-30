import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K7P2Q2
namespace Cached8101.Cross.BlockBudget.P17Typed9X9K7P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨13,4,4,4⟩,⟨⟨16806,0,14472,2108,5619,2580,5190,77496,22374,40164,65460⟩,5712,4896,1496,1496,272⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨13,4,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨16806,0,14472,2108,5619,2580,5190,77496,22374,40164,65460⟩,5712,4896,1496,1496,272⟩,0⟩
theorem valid1:TypeValid c1 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨9,2,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨76,18,108,9,37,0,28,468,78,234,375⟩,69,3,0,3,0⟩,0⟩
theorem valid2:TypeValid c2 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨9,4,2,0⟩,⟨⟨76,18,108,9,37,0,28,468,78,234,375⟩,69,3,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨8,2,2,3⟩),(⟨0,0,1⟩,⟨8,2,3,2⟩),(⟨0,0,1⟩,⟨8,2,4,1⟩),(⟨0,0,1⟩,⟨8,3,2,2⟩),(⟨0,0,1⟩,⟨8,3,3,1⟩),(⟨0,0,1⟩,⟨8,4,2,1⟩),(⟨0,0,1⟩,⟨9,1,1,4⟩),(⟨0,0,1⟩,⟨9,1,2,3⟩),(⟨0,0,1⟩,⟨9,1,3,2⟩),(⟨0,0,1⟩,⟨9,2,1,3⟩),(⟨0,0,1⟩,⟨9,2,2,2⟩),(⟨0,0,1⟩,⟨9,2,3,1⟩),(⟨0,0,1⟩,⟨9,3,1,2⟩),(⟨0,0,1⟩,⟨9,3,2,1⟩),(⟨0,0,1⟩,⟨9,3,3,0⟩),(⟨0,0,1⟩,⟨10,1,1,3⟩),(⟨0,0,1⟩,⟨10,1,2,2⟩),(⟨0,0,1⟩,⟨10,1,3,1⟩),(⟨0,0,1⟩,⟨10,2,1,2⟩),(⟨0,0,1⟩,⟨10,2,2,1⟩),(⟨0,0,1⟩,⟨10,2,3,0⟩),(⟨0,0,1⟩,⟨10,3,1,1⟩),(⟨0,0,1⟩,⟨10,3,2,0⟩),(⟨0,0,1⟩,⟨11,1,1,2⟩),(⟨0,0,1⟩,⟨11,1,2,1⟩),(⟨0,0,1⟩,⟨11,2,1,1⟩),(⟨0,0,1⟩,⟨11,2,2,0⟩),(⟨0,0,1⟩,⟨12,0,0,3⟩),(⟨0,0,1⟩,⟨12,0,1,2⟩),(⟨0,0,1⟩,⟨12,1,0,2⟩),(⟨0,0,1⟩,⟨12,1,1,1⟩),(⟨0,0,1⟩,⟨13,0,0,2⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:TypesTable rest Square17T99K7P2Q2.leftOver 7 9 9 2 2 1 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P17Typed9X9K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P17Typed9X9K7P2Q2.checked
