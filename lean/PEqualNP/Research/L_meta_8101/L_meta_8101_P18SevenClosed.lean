import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SevenShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18OmissionCharge
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
open Scheme18
attribute [local irreducible] near core vertices pureSigns countTypes actual
set_option maxHeartbeats 1600000

theorem sevenClosed {K f S c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (k:(paired f).card=7)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (pure:(pureSigns K f c).card=2) (opp:(pureSigns K f (!c)).card=2)
    (typed:countTypes K f c=⟨0,0,1⟩) (casesD:offered (actual K f c)):False:=by
  classical
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp pure
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp opp
  have ct:=partsCount K ho c
  obtain ⟨m,one⟩:=Finset.card_eq_one.mp (show (mixed K f c).card=1 by omega)
  have one':mixed K f (!c)={m}:=by rwa [mixed_swap]
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨T⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref T
  have good:=modeBounds K ho pref tight c
  change Allowed K f c (occMode (countTypes K f c).l (countTypes K f c).b) ∧
    Allowed K f (!c) (occMode (countTypes K f c).r (countTypes K f c).b) at good
  rw [typed] at good
  have aa:(core K.A K.B (!(!c))).card=9:=by simpa only [Bool.not_not] using a
  have same:actual K f (!c)=actual K f c:=by
    rw [actualFlip];rcases casesD with eq|eq|eq <;> rw [eq] <;> rfl
  have right:=sevenProfile ho pref k b aa good.2 xy pair' one' T G (same ▸ casesD)
  have left:=sevenProfile ho pref k a b good.1 ij pair one R F casesD
  obtain ⟨_,sideL,l10,l12⟩:=left
  obtain ⟨ne,_,r10,r12⟩:=right
  have hlow:=lowExtra ho pref pair one R F sideL
  have fr:(fringe K f c).card=2:=by rw [fringeCount ho pref,a,k]
  rcases casesD with ten|eleven|twelve
  · have z:(actual K f c).z=10:=ten ▸ rfl
    have z':(actual K f (!c)).z=10:=same ▸ z
    obtain ⟨low,lmem,thin⟩:=hlow.1 (by have :=(l10 z).1;omega)
    obtain ⟨_,ns,es,impossible⟩:=r10 z'
    have cap:=threeCap ho pref T k aa xy pair' one' z' ns es lmem thin
    have dm:=demandCap ho pref T G k b xy pair' one' good.2 cap
    exact Nat.not_lt_of_ge dm impossible
  · exact ne (same.trans eleven ▸ rfl)
  · have z:(actual K f c).z=12:=twelve ▸ rfl
    have z':(actual K f (!c)).z=12:=same ▸ z
    have cap:=hlow.2 (l12 z).1
    exact Nat.not_lt_of_ge (demandCap ho pref T G k b xy pair' one' good.2 cap) (r12 z').2
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.sevenClosed
