import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Table9X9K8P2Q2
namespace Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q2
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨14,2,2,4⟩,⟨⟨29,3,24,3,11,1,6,192,36,108,144⟩,30,18,0,6,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c1:Cert:=⟨⟨14,2,2,4⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨29,3,24,3,11,1,6,192,36,108,144⟩,30,18,0,6,0⟩,0⟩
theorem valid1:TypeValid c1 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c2:Cert:=⟨⟨14,1,1,2⟩,⟨⟨29,7,20,3,11,0,6,147,36,72,101⟩,17,8,1,4,0⟩,⟨⟨30,7,17,3,12,0,6,147,36,74,101⟩,18,8,4,4,0⟩,0⟩
theorem valid2:TypeValid c2 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c3:Cert:=⟨⟨14,1,1,1⟩,⟨⟨13,4,16,3,4,0,12,81,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid3:TypeValid c3 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c4:Cert:=⟨⟨12,1,2,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨13,4,16,3,4,0,12,81,18,24,61⟩,0,0,0,0,0⟩,0⟩
theorem valid4:TypeValid c4 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c5:Cert:=⟨⟨12,2,1,1⟩,⟨⟨13,4,16,3,4,0,12,81,18,24,61⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid5:TypeValid c5 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c6:Cert:=⟨⟨13,0,1,2⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨24,18,42,6,6,0,24,222,36,78,150⟩,22,0,0,7,0⟩,0⟩
theorem valid6:TypeValid c6 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c7:Cert:=⟨⟨13,1,0,2⟩,⟨⟨24,18,42,6,6,0,24,222,36,78,150⟩,22,0,0,7,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid7:TypeValid c7 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def c8:Cert:=⟨⟨14,0,1,1⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,⟨⟨12,9,30,6,3,0,33,165,18,48,123⟩,14,0,0,5,0⟩,0⟩
theorem valid8:TypeValid c8 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨0,0,2⟩,⟨12,0,0,4⟩),(⟨0,0,2⟩,⟨12,0,1,3⟩),(⟨0,0,2⟩,⟨12,1,0,3⟩),(⟨0,0,2⟩,⟨12,1,1,2⟩),(⟨0,0,2⟩,⟨13,0,0,3⟩),(⟨0,0,2⟩,⟨13,1,1,1⟩),(⟨0,0,2⟩,⟨14,0,0,2⟩)]
def cs:List Cert:=[c0,c1,c2,c3,c4,c5,c6,c7,c8]
theorem checked:TypesTable rest Square20T99K8P2Q2.leftOver 8 9 9 2 2 2 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
end Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q2
#print axioms Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q2.checked
