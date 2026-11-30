import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K7P2Q3
namespace Cached8101.Cross.BlockBudget.P21Marker9X11K7P2Q3
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨7,3,7,0⟩,⟨⟨6,0,9,1,3,0,2,36,6,88,88⟩,5,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨6,3,4,3⟩,⟨⟨6,0,0,1,3,0,2,20,6,67,67⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨6,2,4,4⟩,⟨⟨6,0,0,1,3,0,2,20,6,67,67⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨6,5,4,1⟩,⟨⟨6,0,0,1,3,0,2,20,6,67,67⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:MarkerValid c3 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨6,4,4,2⟩,⟨⟨6,0,0,1,3,0,2,20,6,67,67⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:MarkerValid c4 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨6,4,6,0⟩,⟨⟨12,0,16,2,6,0,4,60,12,162,162⟩,8,0,0,0,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:MarkerValid c5 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨8,1,6,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨22,0,0,5,11,0,10,254,22,787,787⟩,78,20,26,20,0⟩,0⟩
theorem valid6:MarkerValid c6 7 9 11 2 3 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨6,2,5,3⟩),(⟨0,0,0⟩,⟨6,2,6,2⟩),(⟨0,0,0⟩,⟨6,3,5,2⟩),(⟨0,0,0⟩,⟨6,3,6,1⟩),(⟨0,0,0⟩,⟨6,4,5,1⟩),(⟨0,0,0⟩,⟨7,2,4,3⟩),(⟨0,0,0⟩,⟨7,2,5,2⟩),(⟨0,0,0⟩,⟨7,2,6,1⟩),(⟨0,0,0⟩,⟨7,3,4,2⟩),(⟨0,0,0⟩,⟨7,3,5,1⟩),(⟨0,0,0⟩,⟨7,4,4,1⟩),(⟨0,0,0⟩,⟨8,1,4,3⟩),(⟨0,0,0⟩,⟨8,1,5,2⟩),(⟨0,0,0⟩,⟨8,2,4,2⟩),(⟨0,0,0⟩,⟨8,2,5,1⟩),(⟨0,0,0⟩,⟨8,2,6,0⟩),(⟨0,0,0⟩,⟨8,3,4,1⟩),(⟨0,0,0⟩,⟨9,1,3,3⟩),(⟨0,0,0⟩,⟨9,1,4,2⟩),(⟨0,0,0⟩,⟨9,1,5,1⟩),(⟨0,0,0⟩,⟨9,2,3,2⟩),(⟨0,0,0⟩,⟨9,2,4,1⟩),(⟨0,0,0⟩,⟨10,0,3,3⟩),(⟨0,0,0⟩,⟨10,0,4,2⟩),(⟨0,0,0⟩,⟨10,1,3,2⟩),(⟨0,0,0⟩,⟨10,1,4,1⟩),(⟨0,0,0⟩,⟨11,0,3,2⟩),(⟨0,0,0⟩,⟨11,0,4,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6]
theorem checked:MarkerTable rest (T21A911K7P2Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 7 9 11 2 3 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
end Cached8101.Cross.BlockBudget.P21Marker9X11K7P2Q3
#print axioms Cached8101.Cross.BlockBudget.P21Marker9X11K7P2Q3.checked
