import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ApplyPrice
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X10K7P1Q2T101D10X2X4X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X10K7P1Q2T101D11X1X3X1
namespace Cached8101.Cross.BlockBudget.Front21.P21ExcludeSevenLow
def rows:List SignedRow:=[(7,1,2,⟨1,0,1⟩,⟨10,2,4,0⟩),(7,1,2,⟨1,0,1⟩,⟨11,1,3,1⟩)]
theorem excluded:∀w∈rows,pairCase (leftModel 9 10 4 5 3 w) (rightModel 9 10 4 5 4 w):=by
  intro w yes
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at yes
  rcases yes with rfl|rfl
  · exact fun _ _=>P21Cut9X10K7P1Q2T101D10X2X4X0.no
  · exact fun _ _=>P21Cut9X10K7P1Q2T101D11X1X3X1.no
end Cached8101.Cross.BlockBudget.Front21.P21ExcludeSevenLow
#print axioms Cached8101.Cross.BlockBudget.Front21.P21ExcludeSevenLow.excluded
