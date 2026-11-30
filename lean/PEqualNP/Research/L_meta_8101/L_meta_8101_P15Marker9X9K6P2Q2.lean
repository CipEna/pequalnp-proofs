import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Table9X9K6P2Q2
namespace Cached8101.Cross.BlockBudget.P15Marker9X9K6P2Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨5,3,4,3⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨4,0,0,1,2,0,2,16,4,54,54⟩,2,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨5,5,5,0⟩,⟨⟨36,0,28,9,18,0,18,180,36,540,540⟩,27,0,0,0,7⟩,⟨⟨36,0,28,9,18,0,18,180,36,540,540⟩,27,0,0,0,7⟩,0⟩
theorem valid1:MarkerValid c1 6 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨5,4,3,2⟩,⟨⟨4,2,0,1,2,0,2,16,4,42,42⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:MarkerValid c2 6 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨5,4,4,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨12,0,0,3,6,0,6,56,12,174,174⟩,8,0,8,0,2⟩,0⟩
theorem valid3:MarkerValid c3 6 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨6,4,4,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨33,0,28,9,15,0,18,180,36,531,531⟩,27,0,0,0,7⟩,0⟩
theorem valid4:MarkerValid c4 6 9 9 2 2 4 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,0⟩,⟨6,3,3,2⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4]
theorem checked:MarkerTable rest (Next99K6P2Q2.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d))) 6 9 9 2 2 4 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
end Cached8101.Cross.BlockBudget.P15Marker9X9K6P2Q2
#print axioms Cached8101.Cross.BlockBudget.P15Marker9X9K6P2Q2.checked
