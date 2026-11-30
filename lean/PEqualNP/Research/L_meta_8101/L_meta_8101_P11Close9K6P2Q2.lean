import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final9K6P2Q2D0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Final9K6P2Q2D1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Tables9
namespace Cached8101.Cross.BlockBudget.P11Close9K6P2Q2
theorem closed {K f S c D} (C : State K f S c 6 9 9 2 2 0 D) (res : D∈rest9 6 2 2) : False := by
  change D∈[⟨5,3,3,2⟩,⟨5,4,4,0⟩] at res
  simp only [List.mem_cons,List.not_mem_nil,or_false] at res
  rcases res with rfl|rfl
  · exact P11Final9K6P2Q2D0.closed C
  · exact P11Final9K6P2Q2D1.closed C
end Cached8101.Cross.BlockBudget.P11Close9K6P2Q2
#print axioms Cached8101.Cross.BlockBudget.P11Close9K6P2Q2.closed
