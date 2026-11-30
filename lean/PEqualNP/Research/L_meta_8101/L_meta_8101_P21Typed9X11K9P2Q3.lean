import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K9P2Q3
namespace Cached8101.Cross.BlockBudget.P21Typed9X11K9P2Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨15,0,3,0⟩,⟨⟨9,3,0,1,3,0,2,60,12,33,45⟩,7,3,0,1,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 9 9 11 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨15,0,3,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨0,0,10,2,0,0,0,60,90,22,60⟩,14,0,0,5,0⟩,0⟩
theorem valid1:TypeValid c1 9 9 11 3 4:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨15,0,3,0⟩,⟨⟨26,9,0,6,8,0,24,165,36,48,122⟩,0,0,0,0,0⟩,⟨⟨0,0,20,4,0,0,0,120,180,44,120⟩,28,0,0,10,0⟩,0⟩
theorem valid2:TypeValid c2 9 9 11 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0,c1,c2]
theorem checked:TypesTable rest T21A911K9P2Q3.leftOver 9 9 11 2 3 2 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
end Cached8101.Cross.BlockBudget.P21Typed9X11K9P2Q3
#print axioms Cached8101.Cross.BlockBudget.P21Typed9X11K9P2Q3.checked
