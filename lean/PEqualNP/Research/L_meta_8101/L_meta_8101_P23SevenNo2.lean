import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenCoverage2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D9X1X4X2Packed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D9X2X2X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D9X3X2X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D10X1X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X2X1X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X2X2X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X3X1X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X3X2X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D10X4X1X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D11X1X2X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D11X2X1X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D11X3X1X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D12X1X1X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D7X3X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D7X4X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D8X2X4X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D8X3X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D9X1X3X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D9X2X4X1WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D10X1X3X2WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T001D11X1X1X3WindowPacked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ2T010D9X2X3X2WindowPacked
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenNo2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem noRows:∀w∈P23SevenCoverage2.rows,signedCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw
  simp only [P23SevenCoverage2.rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact P23SevenQ2T010D9X1X4X2.no
  · exact P23SevenQ2T001D9X2X2X3.no
  · exact P23SevenQ2T001D9X3X2X2.no
  · exact P23SevenQ2T010D10X1X4X1.no
  · exact P23SevenQ2T001D10X2X1X3.no
  · exact P23SevenQ2T001D10X2X2X2.no
  · exact P23SevenQ2T001D10X3X1X2.no
  · exact P23SevenQ2T001D10X3X2X1.no
  · exact P23SevenQ2T001D10X4X1X1.no
  · exact P23SevenQ2T001D11X1X2X2.no
  · exact P23SevenQ2T001D11X2X1X2.no
  · exact P23SevenQ2T001D11X3X1X1.no
  · exact P23SevenQ2T001D12X1X1X2.no
  · exact P23SevenQ2T010D7X3X4X2.no
  · exact P23SevenQ2T010D7X4X4X1.no
  · exact P23SevenQ2T010D8X2X4X2.no
  · exact P23SevenQ2T010D8X3X4X1.no
  · exact P23SevenQ2T010D9X1X3X3.no
  · exact P23SevenQ2T010D9X2X4X1.no
  · exact P23SevenQ2T010D10X1X3X2.no
  · exact P23SevenQ2T001D11X1X1X3.no
  · exact P23SevenQ2T010D9X2X3X2.no
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=2):False:=by
  exact applyPhysicalRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e P23SevenCoverage2.rows noRows (P23SevenCoverage2.covered ho pref tight hk ha hb e hp hq)
end Cached8101.Cross.BlockBudget.Front21.P23SevenNo2
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenNo2.excluded
