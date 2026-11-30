import PEqualNP.Research.L_meta_8101.L_meta_8101_P16CleanArithmetic
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BarePhysical
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core taggedInCore)
attribute [local irreducible] core pureSigns
set_option maxHeartbeats 1200000
theorem cleanCut {K f S c} (C:State K f S c 8 11 9 3 2 1 ⟨12,2,0,1⟩)
    (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3) (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3):False:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨i,j,u,ij,iu,ju,tri⟩:=Finset.card_eq_three.mp C.pure
  obtain ⟨s,one⟩:=Finset.card_eq_one.mp C.mixedSize
  have sum (g:OperandId 20→Nat):(∑x∈pureSigns K f c,g x)=g i+g j+g u:=by simp [tri,ij,iu,ju,Nat.add_assoc]
  have free (g:OperandId 20→Nat):(∑x∈freeFor K f c,g x)=g i+g j+g u+g s:=by
    have z:=Finset.sum_sdiff (f:=g) (pureSubsetFree (K:=K) (f:=f) (c:=c));rw [←z,Nat.add_comm,sum];change _+∑x∈mixed K f c,g x=_;rw [one,Finset.sum_singleton]
  have five:Allowed K f c 5:=fun i im=>⟨by omega,fun _=>mixedFive K im⟩
  obtain ⟨vp,vm,_⟩:=Three.validSmall K C.owns C.prefers R F col row five
  rw [C.shared,C.leftSize,C.allocation] at vp
  rw [C.shared,C.allocation] at vm
  let a:=pureBack F i;let b:=pureBack F j;let l:=pureBack F u;let m:=ofItem (mixItem R F s)
  have v (x) (xm:x∈pureSigns K f c):cleanFact (pureBack F x):=cleanFactOf (locOf (vp x xm)) rfl
  have mixed':cleanFact m:=cleanFactOf (locOf (vm s (by simp [one])).1) rfl
  have ct:=F.count C.owns;rw [free,C.shared] at ct
  obtain ⟨g,b'⟩:=FreeRoute.pureCover K C.owns C.prefers c
  change (paired f).card≤_+(actual K f c).y at g
  change (fringe K f c).card≤_+(actual K f c).w at b'
  have fc:(fringe K f c).card=3:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers c),taggedCount C.owns,C.leftSize,C.shared]
  rw [C.shared,C.allocation,sum] at g;rw [fc,C.allocation,sum] at b'
  have cost:=(F.totals C.owns C.prefers).1
  rw [free] at cost;change _≤(actual K f c).z at cost;rw [C.allocation] at cost
  have x:(∑x∈pureSigns K f c,F.t x*FreeRoute.b K f c x)≤(actual K f c).x:=(Finset.sum_le_sum_of_subset pureSubsetFree).trans (F.totals C.owns C.prefers).2
  rw [sum,C.allocation] at x
  apply cleanFour (v i (by simp [tri])) (v j (by simp [tri])) (v u (by simp [tri])) mixed' ct
    (by simpa only [Nat.add_zero] using g) _ x cost
  change 3≤FreeRoute.b K f c i+FreeRoute.b K f c j+FreeRoute.b K f c u+1 at b'
  change 2≤FreeRoute.b K f c i+FreeRoute.b K f c j+FreeRoute.b K f c u;omega
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.cleanCut
