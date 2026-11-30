import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SixTen
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D8X4X2X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D8X4X3X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D8X5X2X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D8X5X3X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X2X2X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X2X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X2X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X3X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X4X2X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X4X3X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X5X2X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X1X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X3X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X4X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X3X1X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X3X2X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X3X3X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X4X1X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X4X2X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X1X1X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X1X2X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X1X3X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X2X1X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X2X2X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X2X3X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X3X1X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D11X3X2X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D12X1X1X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D12X1X2X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D12X2X1X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D12X3X1X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D13X1X1X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D8X2X5X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D9X1X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D9X1X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D9X2X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D9X2X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D10X1X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT010D10X1X4X1Checked
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenClosed
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem noRows : ∀ w ∈ P27SevenTenCoverage.rows, thresholdCase (leftModel 9 10 4 5 3 w) (rightModel 9 10 4 5 4 w) := by
  intro w hw
  simp only [P27SevenTenCoverage.rows,List.mem_cons,List.not_mem_nil,or_false] at hw

  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D8X4X2X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D8X4X3X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D8X5X2X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D8X5X3X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D9X2X2X3.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D9X2X3X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D9X3X2X2.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D9X3X3X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D9X4X2X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D9X4X3X0.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D9X5X2X0.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D10X2X1X3.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D10X2X2X2.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D10X2X3X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D10X2X4X0.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D10X3X1X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D10X3X2X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D10X3X3X0.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D10X4X1X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D10X4X2X0.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D11X1X1X3.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X1X2X2.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT001D11X1X3X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X2X1X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X2X2X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X2X3X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X3X1X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D11X3X2X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D12X1X1X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D12X1X2X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D12X2X1X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D12X3X1X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P27SevenTenT001D13X1X1X1.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D8X2X5X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D9X1X3X3.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D9X1X4X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D9X2X3X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D9X2X4X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D10X1X3X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P27SevenTenT010D10X1X4X1.no)))
theorem excluded {K f S c} (ho : ∀ u, Owns K.A K.B u (f u)) (pref : PrefersSingles K.A K.B f)
    (tight : Matching.TightSet K (paired f).card S) (hk : (paired f).card = 7)
    (ha : (core K.A K.B c).card = 9) (hb : (core K.A K.B (!c)).card = 10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c)) = 16)
    (hp : (pureSigns K f c).card = 2) (hq : (pureSigns K f (!c)).card = 2) : False := by
  exact applyThresholdRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e P27SevenTenCoverage.rows noRows
    (P27SevenTenCoverage.covered ho pref tight hk ha hb e hp hq)

def constraint (K : Candidate) : Prop := ∀ c,
  (core K.A K.B c).card = 9 → (core K.A K.B (!c)).card = 10 →
  edges (core K.A K.B c) (core K.A K.B (!c)) ≠ 16
theorem beyondSixteen {K f S} (ho : ∀ u, Owns K.A K.B u (f u)) (pref : PrefersSingles K.A K.B f)
    (tight : Matching.TightSet K (paired f).card S) : constraint K := by
  intro c a b e
  obtain ⟨k,p,q⟩ := P27SixTen.sevenOnly ho pref tight c a b e
  exact excluded ho pref tight k a b e p q
theorem remainingFamilyCount : ((List.range 11).map (fun k => (P21FamiliesFinalCompanion.win10x10 k).length)).sum = 11 := by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenClosed
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SevenTenClosed.beyondSixteen
