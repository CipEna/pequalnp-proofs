import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowBank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X3Y3W5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X3Y3W6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X4Y3W4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X4Y3W5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X5Y3W3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X5Y3W4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X6Y3W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X6Y3W3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X7Y3W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X4Y4W3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X4Y4W4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few5X5Y4W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X5Y4W3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X6Y4W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Few4X5Y5W2
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
set_option maxHeartbeats 1500000
attribute [local irreducible] core near vertices pureSigns actual Five17.Valid Fits Five17.TagFit LowBank18.bound
def lowRows:List Caps:=[⟨5,3,3,5⟩,⟨4,3,3,6⟩,⟨5,4,3,4⟩,⟨4,4,3,5⟩,⟨5,5,3,3⟩,⟨4,5,3,4⟩,⟨5,6,3,2⟩,⟨4,6,3,3⟩,⟨4,7,3,2⟩,⟨5,4,4,3⟩,⟨4,4,4,4⟩,⟨5,5,4,2⟩,⟨4,5,4,3⟩,⟨4,6,4,2⟩,⟨4,5,5,2⟩]
theorem forbiddenLow {D:Caps} (mem:D∈lowRows) {r s:Item} (rr:Five17.Valid 6 3 D r) (ss:Five17.Valid 6 3 D s)
    (fit:Fits LowBank18.bound 9 6 3 0 D r s zero) (tag:Five17.TagFit LowBank18.bound 6 3 0 D r s zero):False:=by
  simp only [lowRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.not_mem_nil (Low18.Few5X3Y3W5.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X3Y3W6.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few5X4Y3W4.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X4Y3W5.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few5X5Y3W3.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X5Y3W4.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few5X6Y3W2.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X6Y3W3.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X7Y3W2.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few5X4Y4W3.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X4Y4W4.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few5X5Y4W2.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X5Y4W3.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X6Y4W2.checked rr ss fit tag)
  · exact List.not_mem_nil (Low18.Few4X5Y5W2.checked rr ss fit tag)
end Cached8101.Cross.BlockBudget.Fringe18
