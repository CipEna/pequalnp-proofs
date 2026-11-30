import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P2Q3
namespace Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,0,2,1⟩,⟨⟨164,24,234,24,47,0,66,714,234,282,570⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,0,2,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,3,0,0,0,0,0,24,0,18,18⟩,13,0,0,4,0⟩,0⟩
theorem valid1:TypeValid c1 8 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Next910K8P2Q3.leftOver 8 9 10 2 3 1 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q3.checked
