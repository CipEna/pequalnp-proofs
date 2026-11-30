import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FivePositive
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18PartnerOverlap
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns actual
set_option maxHeartbeats 1600000

theorem oriented {K f c i j} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ij:i≠j)
    (alt:guardPattern (pureItem R F i) (pureItem R F j) ∨ guardPattern (pureItem R F j) (pureItem R F i)):
    ∃a b:OperandId 20,a≠b ∧ FreeRoute.g K f c a=1 ∧ 1≤FreeRoute.b K f c b ∧
      5≤ce (F.t a) (FreeRoute.g K f c a)+ce (F.t b) (FreeRoute.g K f c b):=by
  rcases alt with one|two
  · exact ⟨i,j,ij,one⟩
  · exact ⟨j,i,ij.symm,two⟩

theorem closed {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (pure:(pureSigns K f c).card=2) (opp:(pureSigns K f (!c)).card=2)
    (alloc:actual K f c=six ∨ actual K f c=seven):False:=by
  classical
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  have nil':mixed K f (!c)=∅:=by rwa [mixed_swap]
  have same:actual K f (!c)=actual K f c:=by rw [actualFlip];rcases alloc with eq|eq <;> rw [eq] <;> rfl
  have alloc':actual K f (!c)=six ∨ actual K f (!c)=seven:=same ▸ alloc
  have aa:(core K.A K.B (!(!c))).card=9:=by rwa [Bool.not_not]
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp pure
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp opp
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨Q⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref Q
  have left:=fivePositive ho pref k a b ij pair nil R F alloc
  have right:=fivePositive ho pref k b aa xy pair' nil' Q G alloc'
  have test:5≤dep f (!(!c)) 1:=by simpa only [Bool.not_not] using left
  obtain ⟨z,alt⟩:=(physically ho pref k a b ij pair nil R F alloc).2 (transfer ho pref k ij pair R F right)
  obtain ⟨_,alt'⟩:=(physically ho pref k b aa xy pair' nil' Q G alloc').2 (transfer ho pref k xy pair' Q G test)
  obtain ⟨l,m,lm,lg,guard,lc⟩:=oriented F ij alt
  obtain ⟨v,w,vw,vg,guard',rc⟩:=oriented G xy alt'
  have cap:=forceOverlap ho pref F G lm vw guard guard'
  rw [z,lg,vg] at cap
  rw [lg] at lc;rw [vg] at rc
  omega
end Cached8101.Cross.BlockBudget.Six18
#print axioms Cached8101.Cross.BlockBudget.Six18.closed
