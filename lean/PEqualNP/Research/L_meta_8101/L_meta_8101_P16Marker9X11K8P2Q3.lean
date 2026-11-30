import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Typed9X11K8P2Q3
namespace Cached8101.Cross.BlockBudget.P16Marker9X11K8P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,0,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,1,0,2,0,0,0,36,0,14,33⟩,9,0,0,4,0⟩,0⟩
theorem valid0:MarkerValid c0 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨9,1,3,2⟩,⟨⟨1166,276,0,150,491,0,300,4170,1350,2010,3342⟩,180,108,0,54,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨9,1,4,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨9,1,0,2,4,0,4,36,10,14,33⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨9,2,3,1⟩,⟨⟨1166,276,0,150,491,0,300,4170,1350,2010,3342⟩,180,108,0,54,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨9,2,4,0⟩,⟨⟨88,21,54,12,34,0,24,438,108,204,348⟩,36,9,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:MarkerValid c4 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨10,2,3,0⟩,⟨⟨105,24,64,14,42,0,28,528,126,252,420⟩,49,12,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:MarkerValid c5 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨11,0,2,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,1,0,2,0,0,0,36,0,14,33⟩,9,0,0,4,0⟩,0⟩
theorem valid6:MarkerValid c6 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨11,0,3,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,1,0,2,0,0,0,36,0,14,33⟩,9,0,0,4,0⟩,0⟩
theorem valid7:MarkerValid c7 8 9 11 2 3 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨10,1,3,1⟩),(⟨0,0,1⟩,⟨11,1,2,1⟩),(⟨0,0,1⟩,⟨12,0,2,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked:MarkerTable rest P16Typed9X11K8P2Q3.rest 8 9 11 2 3 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
end Cached8101.Cross.BlockBudget.P16Marker9X11K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.P16Marker9X11K8P2Q3.checked
