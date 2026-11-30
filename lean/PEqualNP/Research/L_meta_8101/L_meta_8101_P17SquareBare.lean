import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FiveRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers

namespace Cached8101.Cross.BlockBudget.SqBare17
open SixCore (core taggedInCore)
open Bare16 (BRow pureBack metric goal firstLayer secondLayer)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1300000
def localOK (D:Caps) (r:BRow):Prop:=r.t≤6 ∧ r.g≤6 ∧ r.b≤3 ∧
  clear D 5 5 (max r.t r.g) r.b r.t r.g r.b
instance (D r):Decidable (localOK D r):=by unfold localOK;infer_instance
def pairOK (D:Caps) (r s:BRow):Prop:=r.t+s.t=6 ∧ ce r.t r.g+ce s.t s.g≤D.z ∧
  r.t*r.b+s.t*s.b≤D.x ∧ 6≤r.g+s.g+D.y ∧ 3≤r.b+s.b+D.w
instance (D r s):Decidable (pairOK D r s):=by unfold pairOK;infer_instance

theorem pairData {K:Candidate} {f c D} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) {i j} (ne:i≠j) (pair:pureSigns K f c={i,j})
    (zero:(mixed K f c).card=0) (alloc:actual K f c=D) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    let r:=pureBack F i;let s:=pureBack F j
    localOK D r ∧ localOK D s ∧ pairOK D r s:=by
  classical
  let r:=pureBack F i;let s:=pureBack F j
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp zero
  have free:freeFor K f c=pureSigns K f c:=by
    apply Finset.Subset.antisymm _ pureSubsetFree;intro u um;by_contra no
    have bad:u∈mixed K f c:=Finset.mem_sdiff.mpr ⟨um,no⟩;rw [nil] at bad;exact Finset.notMem_empty u bad
  have sum (g:OperandId 20→Nat):(∑u∈pureSigns K f c,g u)=g i+g j:=by rw [pair,Finset.sum_pair ne]
  have vp:=(Five17.validSmall K ho pref R F (fun v _=>maxDegree _ v) (fun v _=>maxDegree _ v) (emptyMode K zero)).1
  rw [k,a,alloc] at vp
  have loc {u} (mem:u∈pureSigns K f c):localOK D (pureBack F u):=by
    obtain ⟨hh,vv,_,th,gh,bv,_,hg,_,e,x,rest⟩:=vp u mem
    exact ⟨th.trans hh,gh.trans hh,bv.trans vv,max_le (th.trans hg) (Nat.le_add_right _ _),Nat.le_add_right _ _,e,x,rest⟩
  have tc:=F.count ho;rw [free,sum,k] at tc
  have cap:=F.totals ho pref;have ze:=cap.1;have xe:=cap.2
  rw [free,sum] at ze xe
  change _≤(actual K f c).z at ze;rw [alloc] at ze
  change _≤(actual K f c).x at xe;rw [alloc] at xe
  obtain ⟨gc,bc⟩:=FreeRoute.pureCover K ho pref c
  change (paired f).card≤_+(actual K f c).y at gc
  change (fringe K f c).card≤_+(actual K f c).w at bc
  have fc:(fringe K f c).card=3:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho,a,k]
  rw [k,sum,alloc] at gc;rw [fc,sum,alloc] at bc
  exact ⟨loc (by simp [pair]),loc (by simp [pair]),tc,ze,xe,gc,bc⟩

def layered (D:Caps) (h:Nat):Prop:=∀r s:BRow,localOK D r → localOK D s → pairOK D r s →
  3≤r.t ∧ 3≤s.t ∧ h≤metric 4 r+metric 4 s
theorem depths {K:Candidate} {f c D h} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (p:(pureSigns K f c).card=2)
    (zero:(mixed K f c).card=0) (alloc:actual K f c=D) (ok:layered D h):
    h≤(depth (tagged f c) (tagged f (!c)) 1).card ∧ 6≤(depth (tagged f (!c)) (tagged f c) 2).card+D.y:=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨i,j,ne,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨r,s,ab⟩:=pairData ho pref k a ne pair zero alloc R F
  obtain ⟨i3,j3,mass⟩:=ok _ _ r s ab
  have up:=firstLayer F ho pref;rw [pair,Finset.sum_pair ne] at up
  have cond:goal 1 0 (∑s∈pureSigns K f c,metric 1 (pureBack F s)):=by
    rw [pair,Finset.sum_pair ne]
    change (if (pureBack F i).t<3 then 1 else 0)+(if (pureBack F j).t<3 then 1 else 0)=0
    simp [Nat.not_lt.mpr i3,Nat.not_lt.mpr j3]
  have lo:=secondLayer F ho pref cond;rw [k,alloc] at lo
  exact ⟨mass.trans up,lo⟩

theorem joint {K:Candidate} {f c D h} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2)
    (zero:(mixed K f c).card=0) (alloc:actual K f c=D) (sym:D.flip=D) (ok:layered D h):6+h≤D.z+D.y:=by
  have lo:=(depths ho pref k a p zero alloc ok).2
  have op:actual K f (!c)=D:=(actualFlip K f c).trans ((congrArg Caps.flip alloc).trans sym)
  have hi:=(depths ho pref k b q (by rw [mixed_swap];exact zero) op ok).1
  simp only [Bool.not_not] at hi
  have bound:=threeDepths (tagged f (!c)) (tagged f c)
  rw [symmetric (tagged f (!c))] at bound
  change _≤(actual K f c).z at bound;rw [alloc] at bound
  omega
end Cached8101.Cross.BlockBudget.SqBare17
#print axioms Cached8101.Cross.BlockBudget.SqBare17.joint
