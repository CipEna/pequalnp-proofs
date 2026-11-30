import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K7P1Q3
namespace Cached8101.Cross.BlockBudget.P21Typed9X11K7P1Q3
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
def c0:Cert:=⟨⟨10,1,4,2⟩,⟨⟨14,18,21,3,5,0,12,177,18,30,75⟩,3,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0⟩,0⟩
theorem valid0:TypeValid c0 7 9 11 3 4:=⟨by decide +kernel,by decide +kernel⟩
def rest:List (TypeCount×Caps):=[(⟨1,0,0⟩,⟨9,1,4,2⟩),(⟨1,0,0⟩,⟨10,0,4,2⟩)]
def cs:List Cert:=[c0]
theorem checked:TypesTable rest T21A911K7P1Q3.leftOver 7 9 11 1 3 1 3 4:=by
  refine ⟨cs,?_,by decide +kernel⟩
  intro C cm
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C;exact valid0
end Cached8101.Cross.BlockBudget.P21Typed9X11K7P1Q3
#print axioms Cached8101.Cross.BlockBudget.P21Typed9X11K7P1Q3.checked
