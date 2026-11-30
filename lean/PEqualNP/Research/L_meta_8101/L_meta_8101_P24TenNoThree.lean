import PEqualNP.Research.L_meta_8101.L_meta_8101_P22SignedInventory
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD7X2X6X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD8X1X5X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD8X2X5X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD9X1X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD9X1X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD9X2X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD9X2X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X0X3X3Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X0X4X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X0X5X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X4X1Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD11X0X3X2Checked
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD11X0X4X1Checked
namespace Cached8101.Cross.BlockBudget.Front21.P24TenNoThree
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem noRows:∀w∈P24TenCoverage.rows,spillCase (leftModel 9 10 4 5 3 w) (rightModel 9 10 4 5 4 w):=by
  intro w hw
  simp only [P24TenCoverage.rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact spillOfDiscount (discountOfSigned P24TenD7X2X6X1.no)
  · exact spillOfDiscount (discountOfSigned P24TenD8X1X5X2.no)
  · exact spillOfDiscount (discountOfSigned P24TenD8X2X5X1.no)
  · exact spillOfDiscount (discountOfSigned P24TenD9X1X3X3.no)
  · exact spillOfDiscount (P24TenD9X1X4X2.no)
  · exact spillOfDiscount (discountOfSigned P24TenD9X2X3X2.no)
  · exact spillOfDiscount (discountOfSigned P24TenD9X2X4X1.no)
  · exact spillOfDiscount (P24TenD10X0X3X3.no)
  · exact spillOfDiscount (P24TenD10X0X4X2.no)
  · exact spillOfDiscount (P24TenD10X0X5X1.no)
  · exact P24TenD10X1X3X2.no
  · exact spillOfDiscount (discountOfSigned P24TenD10X1X4X1.no)
  · exact spillOfDiscount (P24TenD11X0X3X2.no)
  · exact spillOfDiscount (P24TenD11X0X4X1.no)
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2)
    (hq:(pureSigns K f (!c)).card=3):False:=by
  exact applySpillRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e P24TenCoverage.rows noRows
    (P24TenCoverage.covered ho pref tight hk ha hb e hp hq)
def condition (K:Candidate) (f:V→OperandId 20):Prop:=∀c,
  (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 →
  edges (core K.A K.B c) (core K.A K.B (!c))=16 →
  ((paired f).card=6 ∨ (paired f).card=7) ∧ ((pureSigns K f c).card,(pureSigns K f (!c)).card)=(2,2)
theorem twoEach {K f S} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S):condition K f:=by
  intro c a b e
  have inv:=P22SignedInventory.tenInventory ho pref tight a b e
  have low:=allAtLeastSix K ho pref
  have high:=tenAtMostSeven ho pref tight a b e
  have ks:(paired f).card=6 ∨ (paired f).card=7:=by omega
  refine ⟨ks,?_⟩
  rcases ks with k|k
  · simpa only [k,P22SignedInventory.tenPairs,List.mem_cons,List.not_mem_nil,or_false] using inv
  · simp only [k,P22SignedInventory.tenPairs,List.mem_cons,List.not_mem_nil,or_false] at inv
    exact inv.resolve_right (fun eq=>excluded ho pref tight k a b e (congrArg Prod.fst eq) (congrArg Prod.snd eq))
theorem remainingFamilyCount:
    ((List.range 11).map (fun k=>(if k=6 ∨ k=7 then 1 else 0)+(P21FamiliesFinalCompanion.win10x10 k).length)).sum=13:=by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P24TenNoThree
#print axioms Cached8101.Cross.BlockBudget.Front21.P24TenNoThree.twoEach
