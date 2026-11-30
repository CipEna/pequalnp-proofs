import PEqualNP.Research.L_meta_8101.L_meta_8101_P20EightAsymmetric
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 1400000
/-- The shore bearing two pure signs can have any number of vertices and any
fringe-to-fringe incidence count. Every one of its fringe owners must be dormant. -/
theorem crossSizeDormant {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (k:(paired f).card=8) (b:(core K.A K.B (!c)).card=9)
    (lp:(pureSigns K f c).card=2) (rp:(pureSigns K f (!c)).card=3)
    (type:countTypes K f c=⟨1,0,0⟩)
    (z:(actual K f c).z=14) (x:(actual K f c).x=0) (y:(actual K f c).y≤1):False:=by
  classical
  obtain ⟨r,ru⟩:=Finset.card_eq_one.mp (show (fringe K f (!c)).card=1 by rw [Fringe18.fringeCount ho pref,b,k])
  have count:=partsCount K ho c
  obtain ⟨m,mix⟩:=Finset.card_eq_one.mp (show (mixed K f c).card=1 by omega)
  obtain ⟨R⟩:=getProfile K ho pref c
  have dead (q) (qm:q∈fringe K f c):h K f (!c) (f q)=0:=by
    obtain ⟨s,sp,_,held⟩:=corePureSign K ho (Finset.mem_sdiff.mp qm).1
    obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lp
    obtain ⟨j,ne,labels⟩:∃j,s≠j ∧ pureSigns K f c={s,j}:=by
      have choices:s=i ∨ s=j:=by simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using sp
      rcases choices with rfl|rfl
      · exact ⟨j,ij,pair⟩
      · exact ⟨i,ij.symm,pair.trans (Finset.pair_comm ..)⟩
    exact dormantPair R ho pref k ne labels mix qm ru (Finset.mem_inter.mp held).1 z x (by omega)
  obtain ⟨B⟩:=getProfile K ho pref (!c)
  have bounds:=modeBounds K ho pref tight c;rw [type] at bounds
  have bound:Allowed K f (!c) 0:=bounds.2
  have cost:=pureRouteFringe B ho pref (fun t tm=>Nat.eq_zero_of_le_zero
    ((B.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) t).1.trans_eq ((bound t tm).1 rfl)))
    (fun t tm=>by
      obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp tm
      change q∈fringe K f (!(!c)) at qm;rw [Bool.not_not] at qm
      exact Nat.eq_zero_of_le_zero ((B.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) _).1.trans_eq (dead q qm)))
  rw [k,rp,ru,Finset.card_singleton,actualFlip] at cost
  change 2≤(actual K f c).y at cost;omega
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.crossSizeDormant
