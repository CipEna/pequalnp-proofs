import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ClearFringeTags
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ContactProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ThreeExtra
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core near vertices pureSigns actual
set_option maxHeartbeats 1500000
theorem contactClosed {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (eq:actual K f c=contactD):False:=by
  classical
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  have nil':mixed K f (!c)=∅:=by rwa [mixed_swap]
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨x,y,xy,pair'⟩:=Finset.card_eq_two.mp q
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨Q⟩:=getProfile K ho pref (!c);obtain ⟨H⟩:=blockedFreeRoute K ho pref Q
  have opp:actual K f (!c)=contactD:=by rw [actualFlip,eq];rfl
  obtain ⟨w,l,wl,pr,wn,wt,wg,wb,ln,lg,lb⟩:=contactProfile ho pref k a b ij pair nil R F eq
  obtain ⟨w',l',diff,pr',n0,_,_,_,n1,_⟩:=contactProfile ho pref k b (by rwa [Bool.not_not]) xy pair' nil' Q H opp
  have free:freeFor K f c={w,l}:=(bareEq nil).trans pr
  obtain ⟨u,um,v,vm,ne,hu,hv⟩:=twiceThin ho pref free wb lg lb
  have gpos:0<(FreeRoute.G K f c w).card:=by change (pureItem R F w).g=1 at wg;exact Nat.zero_lt_one.trans_le wg.ge
  obtain ⟨heavy,hm⟩:=Finset.card_pos.mp gpos
  have inc:=F.clearIncoming ho pref hm
  change (pureItem R F w).t≤degree (tagged f (!c)) heavy+1 at inc
  have left:heavy∈tagged f (!(!c)):=by rw [Bool.not_not];exact FreeRoute.taggedClearMem hm
  have bound:=twoIfStar Q left (show 4≤degree (tagged f (!c)) heavy by omega) (by rw [opp] <;> decide)
  let X:=unpairedCoreSigns K f (!c)
  have xc:X.card≤3:=by
    have cap:X.card≤(fringe K f (!(!c))).card:=Finset.card_image_le
    rw [Bool.not_not,fringeCount ho pref,a,k] at cap;exact cap
  have sum:=twoLightSum (N:=Q.n) xc (fun s _=>bound s) um vm ne ((Finset.card_le_card (Q.groupInHeld u)).trans hu)
    ((Finset.card_le_card (Q.groupInHeld v)).trans hv)
  have num:=Q.toPacking.groupSum;rw [sumParts K f (!c),pr',nil',Finset.sum_pair diff,Finset.sum_empty,Nat.add_zero,taggedCount ho,k] at num
  change (pureItem Q H w').n+(pureItem Q H l').n+(∑s∈X,Q.n s)=6 at num;omega
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.contactClosed
