import PEqualNP.Research.L_meta_8101.L_meta_8101_P23EightCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X4X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X5X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X3X4X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X3X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X5X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X3X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X4X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X2X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X4X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X2X2X0
namespace Cached8101.Cross.BlockBudget.Front21.P23EightThree
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
abbrev rows:=P23EightCoverage.rows
theorem noRows:∀w∈rows,signedCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw
  simp only [rows,P23EightCoverage.rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact P23D10X1X4X1.no
  · exact P23D11X1X3X1.no
  · exact P23D9X2X4X1.no
  · exact P23D9X2X5X0.no
  · exact P23D9X3X4X0.no
  · exact P23D10X1X3X2.no
  · exact P23D10X1X5X0.no
  · exact P23D10X2X3X1.no
  · exact P23D10X2X4X0.no
  · exact P23D11X1X2X2.no
  · exact P23D11X1X4X0.no
  · exact P23D11X2X2X1.no
  · exact P23D11X2X3X0.no
  · exact P23D12X1X2X1.no
  · exact P23D12X1X3X0.no
  · exact P23D12X2X2X0.no
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=8)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=3):False:=by
  have no:=applyPhysicalRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e rows noRows
  exact no (P23EightCoverage.covered ho pref tight hk ha hb e hp hq)
end Cached8101.Cross.BlockBudget.Front21.P23EightThree
#print axioms Cached8101.Cross.BlockBudget.Front21.P23EightThree.excluded
