import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X3X2Checked
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns
theorem tenLargeBackupExcluded {K f S c} (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):
    actualRow K f c≠(7,2,3,⟨0,0,0⟩,⟨10,1,3,2⟩):=by
  let w:SignedRow:=(7,2,3,⟨0,0,0⟩,⟨10,1,3,2⟩)
  have no:∀v∈[w],spillCase (leftModel 9 10 4 5 3 v) (rightModel 9 10 4 5 4 v):=by
    intro v mem;simp only [List.mem_singleton] at mem;subst v;exact P24TenD10X1X3X2.no
  have bad:=applySpillRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e [w] no
  intro eq;exact bad (List.mem_singleton.mpr eq)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.tenLargeBackupExcluded
