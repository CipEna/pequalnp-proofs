import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X11K7P1Q2
namespace Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,2,6,5⟩,⟨⟨31,0,0,9,10,0,24,0,42,60,141⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 11 1 2 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨10,1,3,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨72,4,4,19,34,0,38,540,76,289,460⟩,96,34,36,17,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 11 1 2 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1]
theorem checked:MarkerTable rest P21Typed9X11K7P1Q2.rest 7 9 11 1 2 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl
  · exact valid0
  · exact valid1
end Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X11K7P1Q2.checked
