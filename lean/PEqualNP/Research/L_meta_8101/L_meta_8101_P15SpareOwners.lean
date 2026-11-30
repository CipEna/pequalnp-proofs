import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SpareArithmetic
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Narrow
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] vertices near core pureSigns
set_option maxHeartbeats 1000000
/-- On a shore with a single opposite fringe owner and no mixed signs,
primary routes and clear-fringe backup routes must use the same three
physical pure labels. -/
theorem spareOwners (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (mix:(mixed K f c).card=0)
    (vc:(fringe K f (!c)).card=1) (uc:2≤(fringe K f c).card)
    (z:(actual K f c).z≤12) (x:(actual K f c).x≤2) (w:(actual K f c).w≤1):False:=by
  classical
  obtain ⟨u,uu⟩:=Finset.card_eq_one.mp vc
  have free:freeFor K f c=pureSigns K f c:=by
    apply Finset.Subset.antisymm _ pureSubsetFree
    intro s sf;by_contra np
    have bad:s∈mixed K f c:=Finset.mem_sdiff.mpr ⟨sf,np⟩
    rw [Finset.card_eq_zero.mp mix] at bad;exact Finset.notMem_empty _ bad
  have label:labelsAll K f c=insert (f u) (pureSigns K f c):=by
    unfold labelsAll;rw [free]
    change _∪(fringe K f (!c)).image f=_
    rw [uu,Finset.image_singleton,Finset.union_comm,Finset.singleton_union]
  have absent:f u∉pureSigns K f c:=fun h=>memUnused.mp (Finset.mem_sdiff.mp (pureSubsetFree h)).1 u rfl
  obtain ⟨a,b,d,ab,ad,bd,three⟩:=Finset.card_eq_three.mp p
  have sum3 (g:OperandId 20→Nat):(∑s∈pureSigns K f c,g s)=g a+g b+g d:=by
    rw [three];simp [ab,ad,bd,Nat.add_assoc]
  have sum4 (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g a+g b+g d+g (f u):=by
    rw [label,Finset.sum_insert absent,sum3];omega
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let N:=R.n;let H:=ProfileRoute.h K f c;let Vv:=ProfileRoute.v K f c;let B:=F.t
  have bound (s):N s≤3:=R.toPacking.groupCapThree s
  have nh (s):N s≤H s:=Finset.card_le_card (R.groupInHeld s)
  have bh (s):B s≤H s:=Finset.card_le_card (F.inHeld s)
  have ncnt:∑s∈labelsAll K f c,N s=8:=R.toPacking.groupSum.trans ((taggedCount ho c).trans k)
  have bcnt:=F.count ho;rw [free,k,sum3] at bcnt
  have ⟨hn,vn⟩:=pureNeeds K ho pref c;rw [taggedCount ho,k,sum3] at hn;rw [sum3] at vn
  have ⟨en,ou⟩:=R.totalCharges;rw [sum4] at en ou ncnt
  change N a*(H a-1)+N b*(H b-1)+N d*(H d-1)+N (f u)*(H (f u)-1)≤(actual K f c).z at en
  change N a*Vv a+N b*Vv b+N d*Vv d+N (f u)*Vv (f u)≤(actual K f c).x at ou
  have extra:=Nat.mul_le_mul_left (N (f u)) (Nat.sub_le_sub_right (nh (f u)) 1)
  have two (s) (sm:s∈pureSigns K f c) (v:2≤Vv s):B s≤2:=by
    let clear:=FreeRoute.b K f c s
    have rem:Vv s≤clear+(actual K f c).w:=(FreeRoute.clearBounds K f c s).2.2.2
    have pos:1≤clear:=by omega
    have per: B s*clear≤(actual K f c).x:=
      (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (free ▸ sm : s∈freeFor K f c)).trans (F.totals ho pref).2
    have lower:=Nat.mul_le_mul_left (B s) pos
    rw [Nat.mul_one] at lower;omega
  have mem (s) (m:s∈({a,b,d}:Finset (OperandId 20))):s∈pureSigns K f c:=three ▸ m
  exact spareArithmetic (bound a) (bound b) (bound d) (bound _) ncnt (nh a) (nh b) (nh d) hn
    (uc.trans vn) bcnt.ge (bh a) (bh b) (bh d)
    (two a (mem _ (by simp))) (two b (mem _ (by simp))) (two d (mem _ (by simp)))
     (show N a*(H a-1)+N b*(H b-1)+N d*(H d-1)+N (f u)*(N (f u)-1)≤12 by omega) (show N a*Vv a+N b*Vv b+N d*Vv d≤2 by omega)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.spareOwners
