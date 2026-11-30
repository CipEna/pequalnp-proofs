import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Table9X9K7P1Q2
namespace Cached8101.Cross.BlockBudget.P20Typed9X9K7P1Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨11,1,2,2⟩,⟨⟨13,12,18,3,4,0,12,126,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨11,1,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,42,0,30,30⟩,14,6,0,3,0⟩,0⟩
theorem valid1:TypeValid c1 7 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Square20T99K7P1Q2.leftOver 7 9 9 1 2 2 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P20Typed9X9K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P20Typed9X9K7P1Q2.checked
