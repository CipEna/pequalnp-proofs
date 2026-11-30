import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K7P2Q3
namespace Cached8101.Cross.BlockBudget.P15Marker9X10K7P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,2,4,1⟩,⟨⟨16,0,0,3,7,0,6,60,18,195,195⟩,6,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 10 2 3 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨9,1,3,2⟩),(⟨0,0,0⟩,⟨10,0,3,2⟩),(⟨0,0,0⟩,⟨10,0,4,1⟩)]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest (Next910K7P2Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 7 9 10 2 3 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P15Marker9X10K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X10K7P2Q3.checked
