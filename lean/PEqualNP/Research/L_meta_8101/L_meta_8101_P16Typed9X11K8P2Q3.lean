import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K8P2Q3
namespace Cached8101.Cross.BlockBudget.P16Typed9X11K8P2Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨13,2,4,2⟩,⟨⟨39,4,20,4,15,0,8,243,48,152,212⟩,33,11,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨13,2,4,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨354,0,60,12,165,86,24,1206,378,966,1062⟩,282,36,222,18,46⟩,0⟩
theorem valid1:TypeValid c1 8 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨11,1,3,0⟩,⟨⟨10,1,17,1,4,0,2,45,12,24,40⟩,5,1,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid2:TypeValid c2 8 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨10,1,4,0⟩,⟨⟨118,5,196,12,46,0,24,486,144,276,456⟩,54,5,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 8 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨13,0,1,1⟩,⟨⟨24,0,78,18,6,0,108,1008,36,522,738⟩,220,108,0,57,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 8 9 11 3 3:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,1⟩,⟨9,1,3,2⟩),(⟨0,0,1⟩,⟨9,1,4,1⟩),(⟨0,0,1⟩,⟨9,2,3,1⟩),(⟨0,0,1⟩,⟨9,2,4,0⟩),(⟨0,0,1⟩,⟨10,0,3,2⟩),(⟨0,0,1⟩,⟨10,0,4,1⟩),(⟨0,0,1⟩,⟨10,1,3,1⟩),(⟨0,0,1⟩,⟨10,2,3,0⟩),(⟨0,0,1⟩,⟨11,0,2,2⟩),(⟨0,0,1⟩,⟨11,0,3,1⟩),(⟨0,0,1⟩,⟨11,1,2,1⟩),(⟨0,0,1⟩,⟨12,0,2,1⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4]
theorem checked:TypesTable rest Eleven911K8P2Q3.leftOver 8 9 11 2 3 1 3 3:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
end Cached8101.Cross.BlockBudget.P16Typed9X11K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.P16Typed9X11K8P2Q3.checked
