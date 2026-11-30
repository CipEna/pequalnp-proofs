import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenCoverage3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X6X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X6X0WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D10X0X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D11X0X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D6X2X5X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D6X2X6X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D6X3X5X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D6X3X6X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X4X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X1X4X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X1X5X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X5X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X3X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X5X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X2X3X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X2X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D10X0X3X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D10X1X3X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D10X1X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D11X0X3X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D6X4X5X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X4X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X3X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X3X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X3X5X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenNo3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem noRows:∀w∈P23SevenCoverage3.rows,discountCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw
  simp only [P23SevenCoverage3.rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact discountOfSigned P23SevenQ3T000D7X2X6X1.no
  · exact discountOfSigned P23SevenQ3T000D8X2X6X0.no
  · exact discountOfSigned P23SevenQ3T000D10X0X4X2.no
  · exact discountOfSigned P23SevenQ3T000D11X0X4X1.no
  · exact discountOfSigned P23SevenQ3T000D6X2X5X3.no
  · exact discountOfSigned P23SevenQ3T000D6X2X6X2.no
  · exact discountOfSigned P23SevenQ3T000D6X3X5X2.no
  · exact discountOfSigned P23SevenQ3T000D6X3X6X1.no
  · exact discountOfSigned P23SevenQ3T000D7X4X4X1.no
  · exact P23SevenQ3T000D8X1X4X3.no
  · exact discountOfSigned P23SevenQ3T000D8X1X5X2.no
  · exact discountOfSigned P23SevenQ3T000D8X2X5X1.no
  · exact P23SevenQ3T000D9X1X3X3.no
  · exact discountOfSigned P23SevenQ3T000D9X1X5X1.no
  · exact P23SevenQ3T000D9X2X3X2.no
  · exact discountOfSigned P23SevenQ3T000D9X2X4X1.no
  · exact discountOfSigned P23SevenQ3T000D10X0X3X3.no
  · exact P23SevenQ3T000D10X1X3X2.no
  · exact discountOfSigned P23SevenQ3T000D10X1X4X1.no
  · exact discountOfSigned P23SevenQ3T000D11X0X3X2.no
  · exact discountOfSigned P23SevenQ3T000D6X4X5X1.no
  · exact discountOfSigned P23SevenQ3T000D7X2X4X3.no
  · exact discountOfSigned P23SevenQ3T000D7X3X4X2.no
  · exact discountOfSigned P23SevenQ3T000D8X3X4X1.no
  · exact discountOfSigned P23SevenQ3T000D7X3X5X1.no
  · exact P23SevenQ3T000D7X2X5X2.no
  · exact P23SevenQ3T000D9X1X4X2.no
  · exact P23SevenQ3T000D8X2X4X2.no
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=3):False:=by
  exact applyDiscountRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e P23SevenCoverage3.rows noRows (P23SevenCoverage3.covered ho pref tight hk ha hb e hp hq)
end Cached8101.Cross.BlockBudget.Front21.P23SevenNo3
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenNo3.excluded
