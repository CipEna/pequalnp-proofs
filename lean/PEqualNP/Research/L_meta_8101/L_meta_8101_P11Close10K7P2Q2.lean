import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K7P2Q2D5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Tables10
namespace Cached8101.Cross.BlockBudget.P11Close10K7P2Q2
theorem closed {K f S c D} (C : State K f S c 7 9 10 2 2 1 D) (res : D∈rest10 7 2 2) : False := by
  change D∈[⟨8,2,2,2⟩,⟨9,1,1,3⟩,⟨9,1,2,2⟩,⟨9,2,1,2⟩,⟨10,1,1,2⟩,⟨11,1,1,1⟩] at res
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with rfl|rfl|rfl|rfl|rfl|rfl
  · exact P11Final10K7P2Q2D0.closed C
  · exact P11Final10K7P2Q2D1.closed C
  · exact P11Final10K7P2Q2D2.closed C
  · exact P11Final10K7P2Q2D3.closed C
  · exact P11Final10K7P2Q2D4.closed C
  · exact P11Final10K7P2Q2D5.closed C
end Cached8101.Cross.BlockBudget.P11Close10K7P2Q2
#print axioms Cached8101.Cross.BlockBudget.P11Close10K7P2Q2.closed
