import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Typed9X9K6P1Q2
namespace Cached8101.Cross.BlockBudget.P20Marker9X9K6P1Q2
set_option maxHeartbeats 65000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨8,3,4,3⟩,⟨⟨151,0,0,45,67,0,96,216,168,585,672⟩,72,0,48,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:MarkerValid c0 6 9 9 1 2 5 5:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[]
def cs:List Cert:=[c0]
theorem checked:MarkerTable rest P20Typed9X9K6P1Q2.rest 6 9 9 1 2 5 5:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P20Marker9X9K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.P20Marker9X9K6P1Q2.checked
