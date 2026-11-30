import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Table9X9K8P2Q3
namespace Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨14,0,1,1⟩,⟨⟨101,15,144,15,29,0,42,444,144,174,354⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 8 9 9 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,0⟩,⟨14,0,1,1⟩)]
def cs:List Cert:=[c0]
theorem checked:TypesTable rest Square20T99K8P2Q3.leftOver 8 9 9 2 3 1 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q3
#print axioms Cached8101.Cross.BlockBudget.P20Typed9X9K8P2Q3.checked
