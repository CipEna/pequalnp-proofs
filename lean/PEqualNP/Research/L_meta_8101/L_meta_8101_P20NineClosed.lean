import PEqualNP.Research.L_meta_8101.L_meta_8101_P20NineShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20PartitionCost
namespace Cached8101.Cross.BlockBudget.Owners20.Nine
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1700000

theorem closed {K f S c} (ho:∀a,Owns K.A K.B a (f a)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (k:(paired f).card=9) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (tp:countTypes K f c=⟨0,0,1⟩) (D:actual K f c=⟨16,0,0,0⟩):False:=by
  classical
  let T:=tagged f c;let Vv:=tagged f (!c)
  have kT:T.card=9:=(taggedCount ho c).trans k
  have full:T=core K.A K.B c:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref c) (by rw [a,kT])
  have other:Vv=core K.A K.B (!c):=Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c))
    (by change _≤(tagged f (!c)).card;rw [b,taggedCount ho,k])
  have ct:=partsCount K ho c
  obtain ⟨s,one⟩:=Finset.card_eq_one.mp (show (mixed K f c).card=1 by omega)
  have flipped:mixed K f (!c)={s}:=(mixed_swap K f c).trans one
  have bounds:=modeBounds K ho pref tight c
  rw [tp] at bounds
  change Allowed K f c 1 ∧ Allowed K f (!c) 1 at bounds
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨B⟩:=getProfile K ho pref (!c)
  have ⟨size,_,thin,_⟩:=nineShore R ho pref k other p one bounds.1 D
  have flipD:actual K f (!c)=⟨16,0,0,0⟩:=by rw [actualFlip,D];rfl
  have pos:∀y∈T,1≤degree Vv y:=by simpa only [Bool.not_not] using
    (nineShore B ho pref k (by simpa only [Bool.not_not] using full) q flipped bounds.2 flipD).2.2.2
  have exactSize:(∑i∈pureSigns K f c,h K f c i)=T.card:=by
    rw [Finset.sum_congr rfl (fun i im=>size i im),Finset.sum_const,smul_eq_mul,p,kT]
  let X:=exempt K f c
  have fr:fringe K f (!c)=∅:=by change core K.A K.B (!c)\Vv=∅;rw [←other,Finset.sdiff_self]
  have xe:X=Restricted.omissions K c s:=by simp [X,exempt,one,fr]
  let U:=T\X
  have cap:=partitionBudget R ho pref exactSize (fun i im=>(size i im).ge) pos
  change U.card*2+(T\U).card*1≤edges Vv T at cap
  have cost:edges Vv T=16:=(symmetric _ _).trans (congrArg Caps.z D)
  have split:=Finset.card_sdiff_add_card_inter T X
  have small:(T∩X).card≤1:=(Finset.card_le_card Finset.inter_subset_right).trans (xe.symm ▸ thin)
  have sc:=Finset.card_sdiff_add_card_eq_card (show U⊆T from Finset.sdiff_subset)
  change U.card+_=_ at split
  omega
end Cached8101.Cross.BlockBudget.Owners20.Nine
#print axioms Cached8101.Cross.BlockBudget.Owners20.Nine.closed
