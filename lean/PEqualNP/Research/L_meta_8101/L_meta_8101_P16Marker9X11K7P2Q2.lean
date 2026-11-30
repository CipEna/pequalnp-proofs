import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Typed9X11K7P2Q2
namespace Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨12,1,0,3⟩,⟨⟨0,6,0,3,0,0,0,60,0,18,42⟩,10,0,0,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 11 2 2 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P16Typed9X11K7P2Q2.rest 7 9 11 2 2 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P16Marker9X11K7P2Q2.checked
