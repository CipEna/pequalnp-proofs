import PEqualNP.Research.L_meta_8101.L_meta_8101_P22TwoPureSix
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22SingleCone
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core paired pureSigns
theorem sixSignsExcluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=6)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):False:=by
  have opt:=P21FamiliesFinalCompanion.prove9x11 ho pref tight c ha hb e
  rw [hk] at opt
  have two:=P22SingleCone.needsTwo ho pref tight hk ha hb e
  have pick:∀w∈P21FamiliesFinalCompanion.KShape9X11K6.leftOver,2≤w.1 → w=(2,2):=by decide +kernel
  have eq:((pureSigns K f c).card,(pureSigns K f (!c)).card)=(2,2):=pick _ opt two
  have hp:(pureSigns K f c).card=2:=congrArg Prod.fst eq
  have hq:(pureSigns K f (!c)).card=2:=congrArg Prod.snd eq
  exact twoPureSixFalse ho pref tight hk ha hb e hp hq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.sixSignsExcluded
