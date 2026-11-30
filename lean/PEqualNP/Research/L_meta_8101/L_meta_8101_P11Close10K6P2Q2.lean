import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final10K6P2Q2D5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Tables10
namespace Cached8101.Cross.BlockBudget.P11Close10K6P2Q2
theorem closed {K f S c D} (C : State K f S c 6 9 10 2 2 0 D) (res : D∈rest10 6 2 2) : False := by
  change D∈[⟨5,3,3,3⟩,⟨5,4,3,2⟩,⟨5,4,4,1⟩,⟨5,4,5,0⟩,⟨5,5,4,0⟩,⟨6,4,4,0⟩] at res
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with rfl|rfl|rfl|rfl|rfl|rfl
  · exact P11Final10K6P2Q2D0.closed C
  · exact P11Final10K6P2Q2D1.closed C
  · exact P11Final10K6P2Q2D2.closed C
  · exact P11Final10K6P2Q2D3.closed C
  · exact P11Final10K6P2Q2D4.closed C
  · exact P11Final10K6P2Q2D5.closed C
end Cached8101.Cross.BlockBudget.P11Close10K6P2Q2
#print axioms Cached8101.Cross.BlockBudget.P11Close10K6P2Q2.closed
