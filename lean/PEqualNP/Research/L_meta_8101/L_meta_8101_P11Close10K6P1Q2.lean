import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P1Q2D5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Tables10
namespace Cached8101.Cross.BlockBudget.P11Close10K6P1Q2
theorem closed {K f S c D} (C : State K f S c 6 9 10 1 2 1 D) (res : D∈rest10 6 1 2) : False := by
  change D∈[⟨6,2,4,2⟩,⟨6,3,4,1⟩,⟨6,4,4,0⟩,⟨7,1,3,3⟩,⟨7,3,4,0⟩,⟨8,0,3,3⟩] at res
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with rfl|rfl|rfl|rfl|rfl|rfl
  · exact P11Final10K6P1Q2D0.closed C
  · exact P11Final10K6P1Q2D1.closed C
  · exact P11Final10K6P1Q2D2.closed C
  · exact P11Final10K6P1Q2D3.closed C
  · exact P11Final10K6P1Q2D4.closed C
  · exact P11Final10K6P1Q2D5.closed C
end Cached8101.Cross.BlockBudget.P11Close10K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.P11Close10K6P1Q2.closed
