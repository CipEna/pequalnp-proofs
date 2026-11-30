import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P1Q2
namespace Cached8101.Cross.BlockBudget.P16Typed9X11K7P1Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨9,2,5,4⟩,⟨⟨27,18,21,3,9,0,6,194,36,54,90⟩,6,2,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨9,2,5,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨4116,18,1548,342,1707,0,788,21366,4818,11970,16074⟩,3234,1296,1296,432,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨9,2,5,4⟩,⟨⟨13,18,21,3,4,0,12,168,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨8,1,3,4⟩,⟨⟨15,20,21,3,6,0,12,210,18,36,84⟩,6,4,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 7 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨8,0,4,3⟩)]
def cs:List Cert:=[c0,c1,c2,c3]
theorem checked:TypesTable rest Eleven911K7P1Q2.leftOver 7 9 11 1 2 2 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
end Cached8101.Cross.BlockBudget.P16Typed9X11K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P16Typed9X11K7P1Q2.checked
