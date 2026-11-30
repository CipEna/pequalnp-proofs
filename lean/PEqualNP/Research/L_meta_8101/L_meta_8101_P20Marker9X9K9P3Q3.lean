import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Typed9X9K9P3Q3
namespace Cached8101.Cross.BlockBudget.P20Marker9X9K9P3Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨16,0,0,0⟩)]
def cs:List Cert:=[]
theorem checked:MarkerTable rest P20Typed9X9K9P3Q3.rest 9 9 9 3 3 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
end Cached8101.Cross.BlockBudget.P20Marker9X9K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.P20Marker9X9K9P3Q3.checked
