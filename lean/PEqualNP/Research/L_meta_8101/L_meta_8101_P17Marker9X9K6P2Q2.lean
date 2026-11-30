import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Table9X9K6P2Q2
namespace Cached8101.Cross.BlockBudget.P17Marker9X9K6P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨5,3,5,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨4,0,0,1,2,0,2,16,4,54,54⟩,2,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨5,6,5,0⟩,⟨⟨18,0,12,4,9,0,8,80,18,246,246⟩,12,0,0,0,3⟩,⟨⟨18,0,12,4,9,0,8,80,18,246,246⟩,12,0,0,0,3⟩,0⟩
theorem valid1:MarkerValid c1 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨5,4,3,3⟩,⟨⟨4,0,0,1,2,0,2,16,4,54,54⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨5,4,6,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨20,0,14,5,10,0,10,102,20,300,300⟩,15,2,0,0,3⟩,0⟩
theorem valid3:MarkerValid c3 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨5,5,3,2⟩,⟨⟨4,2,0,1,2,0,2,16,4,42,42⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:MarkerValid c4 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨6,3,5,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨4,0,0,1,2,0,2,25,4,66,66⟩,4,1,3,0,0⟩,0⟩
theorem valid5:MarkerValid c5 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨6,5,3,1⟩,⟨⟨4,0,0,1,2,0,2,25,4,66,66⟩,4,1,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid6:MarkerValid c6 6 9 9 2 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨5,4,4,2⟩),(⟨0,0,0⟩,⟨5,4,5,1⟩),(⟨0,0,0⟩,⟨5,5,4,1⟩),(⟨0,0,0⟩,⟨6,3,3,3⟩),(⟨0,0,0⟩,⟨6,3,4,2⟩),(⟨0,0,0⟩,⟨6,4,3,2⟩),(⟨0,0,0⟩,⟨6,4,4,1⟩),(⟨0,0,0⟩,⟨6,4,5,0⟩),(⟨0,0,0⟩,⟨6,5,4,0⟩),(⟨0,0,0⟩,⟨7,3,3,2⟩),(⟨0,0,0⟩,⟨7,3,4,1⟩),(⟨0,0,0⟩,⟨7,4,3,1⟩),(⟨0,0,0⟩,⟨7,4,4,0⟩),(⟨0,0,0⟩,⟨8,2,2,3⟩),(⟨0,0,0⟩,⟨8,3,3,1⟩),(⟨0,0,0⟩,⟨10,1,1,3⟩),(⟨0,0,0⟩,⟨12,0,0,3⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6]
theorem checked:MarkerTable rest (Square17T99K6P2Q2.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 6 9 9 2 2 5 5:=by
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
end Cached8101.Cross.BlockBudget.P17Marker9X9K6P2Q2
#print axioms Cached8101.Cross.BlockBudget.P17Marker9X9K6P2Q2.checked
