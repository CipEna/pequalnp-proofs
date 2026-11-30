import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K9P3Q4
namespace Cached8101.Cross.BlockBudget.P21Marker9X11K9P3Q4
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨12,0,4,0⟩),(⟨0,0,0⟩,⟨13,0,3,0⟩),(⟨0,0,0⟩,⟨14,0,2,0⟩)]
def cs:List Cert:=[]
theorem checked:MarkerTable rest (T21A911K9P3Q4.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 9 9 11 3 4 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
end Cached8101.Cross.BlockBudget.P21Marker9X11K9P3Q4
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X11K9P3Q4.checked
