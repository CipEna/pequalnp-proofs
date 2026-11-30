import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P2Q3
namespace Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨6,3,5,1⟩),(⟨0,0,0⟩,⟨7,2,4,2⟩),(⟨0,0,0⟩,⟨8,1,4,2⟩),(⟨0,0,0⟩,⟨9,1,3,2⟩)]
def cs:List Cert:=[]
theorem checked:MarkerTable rest (Eleven911K7P2Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 7 9 11 2 3 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
end Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q3.checked
