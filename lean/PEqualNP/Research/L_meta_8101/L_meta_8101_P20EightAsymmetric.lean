import PEqualNP.Research.L_meta_8101.L_meta_8101_P20DormantPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 1300000
theorem eightAsymmetric {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (k:(paired f).card=8) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lp:(pureSigns K f c).card=2) (rp:(pureSigns K f (!c)).card=3)
    (type:countTypes K f c=⟨1,0,0⟩) (caps:actual K f c=⟨14,0,1,1⟩):False:=by
  classical
  obtain ⟨q,qu⟩:=Finset.card_eq_one.mp (show (fringe K f c).card=1 by rw [Fringe18.fringeCount ho pref,a,k])
  obtain ⟨r,ru⟩:=Finset.card_eq_one.mp (show (fringe K f (!c)).card=1 by rw [Fringe18.fringeCount ho pref,b,k])
  have count:=partsCount K ho c
  obtain ⟨m,mix⟩:=Finset.card_eq_one.mp (show (mixed K f c).card=1 by omega)
  have qm:q∈fringe K f c:=qu ▸ Finset.mem_singleton_self _
  obtain ⟨s,sp,_,held⟩:=corePureSign K ho (Finset.mem_sdiff.mp qm).1
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lp
  obtain ⟨z,sz,pure⟩:∃z,s≠z ∧ pureSigns K f c={s,z}:=by
    have s0:s=i ∨ s=j:=by simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using sp
    rcases s0 with rfl|rfl
    · exact ⟨j,ij,pair⟩
    · exact ⟨i,ij.symm,pair.trans (Finset.pair_comm ..)⟩
  obtain ⟨R⟩:=getProfile K ho pref c
  have dead:=dormantPair R ho pref k sz pure mix qm ru (Finset.mem_inter.mp held).1
    (congrArg Caps.z caps) (congrArg Caps.x caps) (by rw [caps];decide)
  obtain ⟨B⟩:=getProfile K ho pref (!c)
  have bounds:=modeBounds K ho pref tight c
  rw [type] at bounds
  have bound:Allowed K f (!c) 0:=bounds.2
  have fr:unpairedCoreSigns K f (!c)={f q}:=by
    change (fringe K f (!(!c))).image f=_
    rw [Bool.not_not,qu,Finset.image_singleton]
  have cost:=pureRouteFringe B ho pref (fun t tm=>Nat.eq_zero_of_le_zero
    ((B.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) t).1.trans_eq ((bound t tm).1 rfl)))
    (fun t tm=>by
      rw [fr] at tm;obtain rfl:=Finset.mem_singleton.mp tm
      exact Nat.eq_zero_of_le_zero ((B.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) _).1.trans_eq dead))
  rw [k,rp,ru,Finset.card_singleton,actualFlip,caps] at cost
  exact (by decide : ¬(8-3*(3-1))*1≤(⟨14,0,1,1⟩:Caps).flip.x) cost
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.eightAsymmetric
