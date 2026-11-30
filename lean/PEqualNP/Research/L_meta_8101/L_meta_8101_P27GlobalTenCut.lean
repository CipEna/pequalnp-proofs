import PEqualNP.Research.L_meta_8101.L_meta_8101_P27UniformBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
namespace Cached8101.Cross.BlockBudget.Front21.P27GlobalTenCut
open SixCore (core)
attribute [local irreducible] core paired pureSigns
set_option maxHeartbeats 1500000

theorem tenSharedImpossible {K f S c} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (tight : Matching.TightSet K (paired f).card S) (k : (paired f).card = 10)
    (a : (core K.A K.B c).card = 10) (b : (core K.A K.B (!c)).card = 10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c)) = 16) : False := by
  have ordCase (d) (hd : (core K.A K.B d).card=10) (he : (core K.A K.B (!d)).card=10)
      (edge : edges (core K.A K.B d) (core K.A K.B (!d))=16)
      (ord : (pureSigns K f d).card ≤ (pureSigns K f (!d)).card) : False := by
    have old := P21FamiliesFinalCompanion.prove10x10 ho pref tight d hd he edge ord
    rw [k] at old
    have counts := (by decide +kernel : ∀ u ∈ P21FamiliesFinalCompanion.win10x10 10, u = (4,4)) _ old
    exact SectorEnergy.tenTen ho pref k hd he (congrArg Prod.fst counts) (congrArg Prod.snd counts)
  rcases le_total (pureSigns K f c).card (pureSigns K f (!c)).card with h|h
  · exact ordCase c a b e h
  · apply ordCase (!c) b
    · simpa only [Bool.not_not] using a
    · simpa only [Bool.not_not, symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
    · simpa only [Bool.not_not] using h
end Cached8101.Cross.BlockBudget.Front21.P27GlobalTenCut
#print axioms Cached8101.Cross.BlockBudget.Front21.P27GlobalTenCut.tenSharedImpossible
