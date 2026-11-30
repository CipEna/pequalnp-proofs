import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ExcludeHigh
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Inv9X10K8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Inv9X10K9
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns countTypes
theorem tenAtMostSeven {K f S c} (o:∀u,Owns K.A K.B u (f u)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):(paired f).card≤7:=by
  by_contra! low
  have hi:=Finset.card_le_card (SixCore.taggedInCore o p c);rw [taggedCount o,a] at hi
  rcases (show (paired f).card=8 ∨ (paired f).card=9 by omega) with eq|eq
  · have h:=P21Inv9X10K8.checked o p t eq a b rfl rfl rfl e
    have covered:∀w∈P21Inv9X10K8.leftOver,(8,w.1,w.2.1,w.2.2.1,w.2.2.2)∈P21ExcludeHigh.rows:=by decide +kernel
    apply applySignedRow o p t a b (Or.inl ⟨rfl,rfl⟩) e P21ExcludeHigh.rows P21ExcludeHigh.excluded
    unfold actualRow;rw [eq];exact covered _ h
  · exact List.not_mem_nil (P21Inv9X10K9.checked o p t eq a b rfl rfl rfl e)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.tenAtMostSeven
