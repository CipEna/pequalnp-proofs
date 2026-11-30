import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenNoThree
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24ThresholdCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X4X3X4Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X4X4X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X4X5X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X5X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X5X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X5X5X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X6X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X6X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X6X5X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD5X7X4X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X3X4Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X4X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X5X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X5X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X6X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X5X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X5X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X5X5X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X6X4X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X4X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X4X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X4X5X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X5X4X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X3X2X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X3X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X4X4X0Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD10X1X1X4Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD12X0X0X4Checked
namespace Cached8101.Cross.BlockBudget.Front21.P27SixTen
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem noRows : ∀ w ∈ P24SixTenCoverage.rows, thresholdCase (leftModel 9 10 4 5 3 w) (rightModel 9 10 4 5 4 w) := by
  intro w hw
  simp only [P24SixTenCoverage.rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X4X3X4.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X4X4X3.no)))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD5X4X5X2.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X5X3X3.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X5X4X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X5X5X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X6X3X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X6X4X1.no)))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD5X6X5X0.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD5X7X4X0.no)))
  · exact thresholdOfSpill (P24SixTenD6X3X3X4.no)
  · exact thresholdOfSpill (P24SixTenD6X3X4X3.no)
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD6X3X5X2.no)))
  · exact thresholdOfSpill (P24SixTenD6X4X3X3.no)
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD6X4X4X2.no))
  · exact thresholdOfSpill (P24SixTenD6X4X5X1.no)
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD6X4X6X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD6X5X3X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD6X5X4X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD6X5X5X0.no))
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD6X6X4X0.no)))
  · exact thresholdOfSpill (P24SixTenD7X3X3X3.no)
  · exact thresholdOfSpill (spillOfDiscount (discountOfSigned (P24SixTenD7X3X4X2.no)))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD7X4X3X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD7X4X4X1.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD7X4X5X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD7X5X4X0.no))
  · exact P24SixTenD8X2X2X4.no
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD8X3X2X3.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD8X3X3X2.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD8X4X4X0.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD10X1X1X4.no))
  · exact thresholdOfSpill (spillOfDiscount (P24SixTenD12X0X0X4.no))
theorem excluded {K f S c} (ho : ∀ u, Owns K.A K.B u (f u)) (pref : PrefersSingles K.A K.B f)
    (tight : Matching.TightSet K (paired f).card S) (hk : (paired f).card = 6)
    (ha : (core K.A K.B c).card = 9) (hb : (core K.A K.B (!c)).card = 10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c)) = 16)
    (hp : (pureSigns K f c).card = 2) (hq : (pureSigns K f (!c)).card = 2) : False := by
  exact applyThresholdRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e P24SixTenCoverage.rows noRows
    (P24SixTenCoverage.covered ho pref tight hk ha hb e hp hq)
def condition (K : Candidate) (f : V → OperandId 20) : Prop := ∀ c,
  (core K.A K.B c).card = 9 → (core K.A K.B (!c)).card = 10 →
  edges (core K.A K.B c) (core K.A K.B (!c)) = 16 →
  (paired f).card = 7 ∧ (pureSigns K f c).card = 2 ∧ (pureSigns K f (!c)).card = 2
theorem sevenOnly {K f S} (ho : ∀ u, Owns K.A K.B u (f u)) (pref : PrefersSingles K.A K.B f)
    (tight : Matching.TightSet K (paired f).card S) : condition K f := by
  intro c a b e
  obtain ⟨counts,pair⟩ := P24TenNoThree.twoEach ho pref tight c a b e
  have hp := congrArg Prod.fst pair
  have hq := congrArg Prod.snd pair
  exact ⟨counts.resolve_left (fun k => excluded ho pref tight k a b e hp hq),hp,hq⟩
theorem remainingFamilyCount :
    ((List.range 11).map (fun k => (if k = 7 then 1 else 0) + (P21FamiliesFinalCompanion.win10x10 k).length)).sum = 12 := by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P27SixTen
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SixTen.sevenOnly
