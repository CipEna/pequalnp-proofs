import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Table9X9K9P3Q3
namespace Cached8101.Cross.BlockBudget.P20Typed9X9K9P3Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨16,0,0,0⟩,⟨⟨76,12,0,9,31,0,0,240,633,108,180⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 9 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨16,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨76,12,0,9,31,0,0,240,633,108,180⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 9 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨16,0,0,0⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Square20T99K9P3Q3.leftOver 9 9 9 3 3 1 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P20Typed9X9K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.P20Typed9X9K9P3Q3.checked
