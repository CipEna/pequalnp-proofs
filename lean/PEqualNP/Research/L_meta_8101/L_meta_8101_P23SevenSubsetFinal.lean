import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D9X1X4X2Packed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D9X2X2X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D9X3X2X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D10X1X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X2X1X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X2X2X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X3X1X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X3X2X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X4X1X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X6X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X1X4X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X3X3WindowPacked
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenSubsetFinal
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
def rows:List SignedRow:=[(7,2,2,⟨0,1,0⟩,⟨9,1,4,2⟩),
(7,2,2,⟨0,0,1⟩,⟨9,2,2,3⟩),
(7,2,2,⟨0,0,1⟩,⟨9,3,2,2⟩),
(7,2,2,⟨0,1,0⟩,⟨10,1,4,1⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,1,3⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,2,2⟩),
(7,2,2,⟨0,0,1⟩,⟨10,3,1,2⟩),
(7,2,2,⟨0,0,1⟩,⟨10,3,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨10,4,1,1⟩),
(7,2,3,⟨0,0,0⟩,⟨7,2,6,1⟩),
(7,2,3,⟨0,0,0⟩,⟨8,1,4,3⟩),
(7,2,3,⟨0,0,0⟩,⟨9,1,3,3⟩)]
theorem noRows:∀w∈rows,discountCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact discountOfSigned P23SevenQ2T010D9X1X4X2.no
  · exact discountOfSigned P23SevenQ2T001D9X2X2X3.no
  · exact discountOfSigned P23SevenQ2T001D9X3X2X2.no
  · exact discountOfSigned P23SevenQ2T010D10X1X4X1.no
  · exact discountOfSigned P23SevenQ2T001D10X2X1X3.no
  · exact discountOfSigned P23SevenQ2T001D10X2X2X2.no
  · exact discountOfSigned P23SevenQ2T001D10X3X1X2.no
  · exact discountOfSigned P23SevenQ2T001D10X3X2X1.no
  · exact discountOfSigned P23SevenQ2T001D10X4X1X1.no
  · exact discountOfSigned P23SevenQ3T000D7X2X6X1.no
  · exact P23SevenQ3T000D8X1X4X3.no
  · exact P23SevenQ3T000D9X1X3X3.no
def window (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 →
  (core K.A K.B (!c)).card=11 → edges (core K.A K.B c) (core K.A K.B (!c))=16 → actualRow K f c∉rows
theorem excludes {K f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S):window K f:=by
  intro c ha hb e
  exact applyDiscountRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e rows noRows
end Cached8101.Cross.BlockBudget.Front21.P23SevenSubsetFinal
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenSubsetFinal.excludes
