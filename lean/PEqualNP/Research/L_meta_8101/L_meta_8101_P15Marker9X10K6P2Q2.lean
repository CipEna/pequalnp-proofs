import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X10K6P2Q2
namespace Cached8101.Cross.BlockBudget.P15Marker9X10K6P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨5,5,5,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨36,0,0,9,18,0,18,164,36,516,516⟩,23,0,20,0,5⟩,0⟩
theorem valid0:MarkerValid c0 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨5,3,4,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨4,2,0,1,2,0,2,16,4,42,42⟩,0,0,0,0,0⟩,0⟩
theorem valid1:MarkerValid c1 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨5,4,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨36,0,0,9,18,0,18,164,36,516,516⟩,23,0,20,0,5⟩,0⟩
theorem valid2:MarkerValid c2 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨5,4,6,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨8,0,0,2,4,0,4,41,8,120,120⟩,6,1,5,0,1⟩,0⟩
theorem valid3:MarkerValid c3 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨5,6,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨12,0,8,3,6,0,6,60,12,180,180⟩,9,0,0,0,2⟩,0⟩
theorem valid4:MarkerValid c4 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨6,3,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨12,0,0,3,6,0,6,81,12,204,204⟩,13,5,9,0,0⟩,0⟩
theorem valid5:MarkerValid c5 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨6,4,5,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨34,0,24,9,16,0,18,204,36,552,552⟩,30,9,0,0,3⟩,0⟩
theorem valid6:MarkerValid c6 6 9 10 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨5,4,3,3⟩),(⟨0,0,0⟩,⟨5,5,3,2⟩),(⟨0,0,0⟩,⟨6,3,3,3⟩),(⟨0,0,0⟩,⟨6,4,3,2⟩),(⟨0,0,0⟩,⟨6,4,4,1⟩),(⟨0,0,0⟩,⟨6,5,4,0⟩),(⟨0,0,0⟩,⟨7,3,3,2⟩),(⟨0,0,0⟩,⟨7,4,4,0⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6]
theorem checked:MarkerTable rest (Next910K6P2Q2.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 6 9 10 2 2 4 4:=by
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
end Cached8101.Cross.BlockBudget.P15Marker9X10K6P2Q2
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X10K6P2Q2.checked
