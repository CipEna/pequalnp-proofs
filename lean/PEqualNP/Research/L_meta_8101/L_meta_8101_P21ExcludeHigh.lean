import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ApplyPrice
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X10K8P2Q2T011D13X0X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X10K8P2Q3T001D13X0X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X10K8P3Q3T000D14X0X0X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Branch9X10K8P2Q3T001D12X0X3X1
namespace Cached8101.Cross.BlockBudget.Front21.P21ExcludeHigh
def rows:List SignedRow:=[(8,2,2,⟨0,1,1⟩,⟨13,0,2,1⟩),(8,2,3,⟨0,0,1⟩,⟨13,0,2,1⟩),(8,3,3,⟨0,0,0⟩,⟨14,0,0,2⟩),(8,2,3,⟨0,0,1⟩,⟨12,0,3,1⟩)]
theorem excluded:∀w∈rows,pairCase (leftModel 9 10 4 5 3 w) (rightModel 9 10 4 5 4 w):=by
  intro w yes
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at yes
  rcases yes with rfl|rfl|rfl|rfl
  · exact fun _ _=>P21Cut9X10K8P2Q2T011D13X0X2X1.no
  · exact fun _ _=>P21Cut9X10K8P2Q3T001D13X0X2X1.no
  · exact fun _ _=>P21Cut9X10K8P3Q3T000D14X0X0X2.no
  · exact fun _ _=>P21Branch9X10K8P2Q3T001D12X0X3X1.no
end Cached8101.Cross.BlockBudget.Front21.P21ExcludeHigh
#print axioms Cached8101.Cross.BlockBudget.Front21.P21ExcludeHigh.excluded
