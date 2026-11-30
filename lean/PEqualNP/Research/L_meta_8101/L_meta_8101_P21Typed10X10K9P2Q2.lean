import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table10X10K9P2Q2
namespace Cached8101.Cross.BlockBudget.P21Typed10X10K9P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨13,0,0,4⟩,⟨⟨8,4,15,1,2,0,3,57,12,34,42⟩,16,0,0,6,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 9 10 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨13,0,0,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨8,4,15,1,2,0,3,57,12,34,42⟩,16,0,0,6,0⟩,0⟩
theorem valid1:TypeValid c1 9 10 10 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,3⟩,⟨12,0,0,4⟩),(⟨0,0,3⟩,⟨13,0,0,3⟩)]
def cs:List Cert:=[c0,c1]
theorem checked:TypesTable rest T21A1010K9P2Q2.leftOver 9 10 10 2 2 3 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P21Typed10X10K9P2Q2
#print axioms Cached8101.Cross.BlockBudget.P21Typed10X10K9P2Q2.checked
