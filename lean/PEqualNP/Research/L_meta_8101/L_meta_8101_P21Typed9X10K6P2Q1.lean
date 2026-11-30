import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K6P2Q1
namespace Cached8101.Cross.BlockBudget.P21Typed9X10K6P2Q1
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,4,3,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨133,75,90,15,37,0,42,810,192,222,402⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 6 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨8,3,1,4⟩,⟨⟨0,0,0,0,0,0,0,12,0,8,8⟩,4,2,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:TypeValid c1 6 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨8,4,3,1⟩,⟨⟨0,0,0,0,0,0,0,51,0,48,48⟩,12,3,11,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 6 9 10 4 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1,c2]
theorem checked:TypesTable rest T21A910K6P2Q1.leftOver 6 9 10 2 1 1 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
end Cached8101.Cross.BlockBudget.P21Typed9X10K6P2Q1
#print axioms Cached8101.Cross.BlockBudget.P21Typed9X10K6P2Q1.checked
