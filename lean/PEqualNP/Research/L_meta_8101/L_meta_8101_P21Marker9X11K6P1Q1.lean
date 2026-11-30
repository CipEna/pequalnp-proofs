import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X11K6P1Q1
namespace Cached8101.Cross.BlockBudget.P21Marker9X11K6P1Q1
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨6,5,6,5⟩,⟨⟨612,0,0,153,306,0,306,306,612,1020,1938⟩,51,0,85,0,0⟩,⟨⟨3012,0,0,753,1506,0,1506,1141,3012,5020,9538⟩,251,6,221,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨6,4,4,3⟩,⟨⟨5,0,0,3,2,0,9,0,6,15,30⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨6,4,2,6⟩,⟨⟨0,0,0,2,0,0,10,0,0,10,22⟩,2,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨6,4,5,1⟩,⟨⟨11,0,0,3,5,0,6,1,12,20,38⟩,1,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨7,2,3,4⟩,⟨⟨12,0,0,8,4,0,24,0,16,42,90⟩,2,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:MarkerValid c4 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨7,3,3,3⟩,⟨⟨12,0,0,8,4,0,24,0,16,42,90⟩,2,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:MarkerValid c5 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨7,3,4,2⟩,⟨⟨3,0,0,2,1,0,6,0,4,10,21⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid6:MarkerValid c6 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨8,2,3,3⟩,⟨⟨16,0,0,14,4,0,46,0,24,72,156⟩,2,0,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid7:MarkerValid c7 6 9 11 1 1 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,1,1⟩,⟨6,4,6,0⟩),(⟨0,1,1⟩,⟨7,3,5,1⟩),(⟨0,1,1⟩,⟨7,3,6,0⟩),(⟨0,1,1⟩,⟨8,2,4,2⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7]
theorem checked:MarkerTable rest P21Typed9X11K6P1Q1.rest 6 9 11 1 1 3 4:=by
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
end Cached8101.Cross.BlockBudget.P21Marker9X11K6P1Q1
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X11K6P1Q1.checked
