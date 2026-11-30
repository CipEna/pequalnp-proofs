import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P3Q3
namespace Cached8101.Cross.BlockBudget.P21Marker9X10K8P3Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨14,0,0,2⟩)]
def cs:List Cert:=[]
theorem checked:MarkerTable rest (T21A910K8P3Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 8 9 10 3 3 4 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
end Cached8101.Cross.BlockBudget.P21Marker9X10K8P3Q3
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X10K8P3Q3.checked
