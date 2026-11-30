import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ContactClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo9X3Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo8X4Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo7X5Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo6X6Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo5X7Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo4X8Y3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo6X5Y4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo5X6Y4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo4X7Y4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo5X5Y5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Solo4X6Y5
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
set_option maxHeartbeats 1500000
attribute [local irreducible] core near vertices pureSigns actual Five17.Valid Fits Five17.TagFit SquareBank17.bound
def oneRows:List Caps:=[⟨9,3,3,1⟩,⟨8,4,3,1⟩,⟨7,5,3,1⟩,⟨6,6,3,1⟩,⟨5,7,3,1⟩,⟨4,8,3,1⟩,⟨6,5,4,1⟩,⟨5,6,4,1⟩,⟨4,7,4,1⟩,⟨5,5,5,1⟩,⟨4,6,5,1⟩]
theorem forbiddenRows {D:Caps} (mem:D∈oneRows) {r s:Item} (rr:Five17.Valid 6 3 D r) (ss:Five17.Valid 6 3 D s)
    (fit:Fits SquareBank17.bound 9 6 3 0 D r s zero) (tag:Five17.TagFit SquareBank17.bound 6 3 0 D r s zero):False:=by
  simp only [oneRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.not_mem_nil (Six18.Solo9X3Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo8X4Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo7X5Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo6X6Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo5X7Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo4X8Y3.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo6X5Y4.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo5X6Y4.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo4X7Y4.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo5X5Y5.checked rr ss fit tag)
  · exact List.not_mem_nil (Six18.Solo4X6Y5.checked rr ss fit tag)
end Cached8101.Cross.BlockBudget.Fringe18
