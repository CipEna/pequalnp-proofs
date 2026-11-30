import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Checked
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem sixThresholdRowExcluded {K f S c} (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):
    actualRow K f c≠(6,2,2,⟨0,0,0⟩,⟨8,2,2,4⟩):=by
  let w:SignedRow:=(6,2,2,⟨0,0,0⟩,⟨8,2,2,4⟩)
  have no:∀v∈[w],thresholdCase (leftModel 9 10 4 5 3 v) (rightModel 9 10 4 5 4 v):=by
    intro v mem;simp only [List.mem_singleton] at mem;subst v;exact P24SixTenD8X2X2X4.no
  have bad:=applyThresholdRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e [w] no
  intro eq;exact bad (List.mem_singleton.mpr eq)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.sixThresholdRowExcluded
