import PEqualNP.Research.L_meta_8101.L_meta_8101_P21NineElevenLastTwo
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Cut9X11K9P3Q4T000D14X0X2X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Cut9X11K9P3Q4T000D13X0X3X0
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def highRows : List SignedRow := [(9,3,4,⟨0,0,0⟩,⟨13,0,3,0⟩),(9,3,4,⟨0,0,0⟩,⟨14,0,2,0⟩)]
theorem noHighRow : ∀w∈highRows,visibleCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw;simp only [highRows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact fun _ _ => P22Cut9X11K9P3Q4T000D13X0X3X0.no
  · exact fun _ _ => P22Cut9X11K9P3Q4T000D14X0X2X0.no
theorem nineElevenAtMostEight {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):(paired f).card≤8:=by
  have top:=Finset.card_le_card (SixCore.taggedInCore ho pref c);rw [taggedCount ho,ha] at top
  by_contra! high;have hk:(paired f).card=9:=by omega
  have opt:=P21FamiliesFinalCompanion.prove9x11 ho pref tight c ha hb e
  rw [hk] at opt
  have eq:((pureSigns K f c).card,(pureSigns K f (!c)).card)=(3,4):=List.mem_singleton.mp opt
  have hp:(pureSigns K f c).card=3:=congrArg Prod.fst eq
  have hq:(pureSigns K f (!c)).card=4:=congrArg Prod.snd eq
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=0:=by omega
  have tt:=typeTotal K f c;rw [hm] at tt
  have zero:countTypes K f c=⟨0,0,0⟩:=by
    obtain ⟨x,y,z,h⟩:∃x y z,countTypes K f c=⟨x,y,z⟩:=by cases countTypes K f c;exact ⟨_,_,_,rfl⟩
    rw [h] at tt;change x+y+z=0 at tt;rw [h];congr 1 <;> omega
  have last:=nineElevenLastTwo ho pref tight hk ha hb e
  apply applyVisibleRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e highRows noHighRow
  unfold actualRow;rw [hk,hp,hq,zero]
  exact (by decide +kernel : ∀D∈elevenNine,(9,3,4,⟨0,0,0⟩,D)∈highRows) _ last
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.nineElevenAtMostEight
