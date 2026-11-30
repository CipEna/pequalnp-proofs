import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K8P2Q2
namespace Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,1,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨12,1,11,1,4,0,2,45,16,24,36⟩,3,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨12,1,1,1⟩,⟨⟨23,2,29,5,8,0,20,210,30,93,153⟩,31,18,0,9,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 8 9 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest Next910K8P2Q2.leftOver 8 9 10 2 2 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.P15Typed9X10K8P2Q2.checked
