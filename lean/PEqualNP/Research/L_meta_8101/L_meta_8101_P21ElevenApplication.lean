import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ApplyPrice
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Cut9X11K9P3Q4T000D12X0X4X0
namespace Cached8101.Cross.BlockBudget.Front21.P21ElevenApplication
open SixCore (core)
def forbidden:SignedRow:=(9,3,4,⟨0,0,0⟩,⟨12,0,4,0⟩)
theorem excluded {K f S c} (o:∀u,Owns K.A K.B u (f u)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):actualRow K f c≠forbidden:=by
  have all:∀w∈[forbidden],pairCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
    intro w wh;obtain rfl:=List.mem_singleton.mp wh
    exact fun _ _=>P21Cut9X11K9P3Q4T000D12X0X4X0.no
  simpa only [List.mem_singleton] using applySignedRow o p t a b (Or.inr (Or.inl ⟨rfl,rfl⟩)) e [forbidden] all
end Cached8101.Cross.BlockBudget.Front21.P21ElevenApplication
#print axioms Cached8101.Cross.BlockBudget.Front21.P21ElevenApplication.excluded
